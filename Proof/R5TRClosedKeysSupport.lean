import R5TRClosedKeysBase
import R5TRNeighbors
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace R5TRClosedKeys.Native
open R5WCode
open BTBMS BTBMS.Scan R5TRTrack R5TRNest R5TRClosed.Range
open R5TRReadback (tapes)
open R5TRSplit (flatten flat spool spooled)
open R4Validity (enc)
variable {E F : Forest} {a : Addr} {b : ℕ} {c : ColAddr} {l : Column} {k p : ℕ} {H : Forest}

def Guard (E : Forest) (a : Addr) (b : ℕ) (c : ColAddr) :=
  c.resolve 0 (number a) = some (address a) ∧ b ≤ c.num 0 ∧
  ∀ o, (o = c ∨ c.resolve 0 (o.num 0) = some o) → b ≤ o.num 0 →
    ∀ L q J, E.colAt o = some L → L[0]? = some (q,J) → q = number a ∨ b ≤ q

theorem parentsSafe (v : InL E) (z : answer (enc E) a = none) (ab : number a < b)
    (safe : Guard E a b c) (col : E.colAt c = some l) (g : l[k]? = some (p,H)) :
    p = number a ∨ b ≤ p := by
  suffices ∀ t, c.num 0 < t → p = number a ∨ b ≤ p from this _ (Nat.lt_succ_self _)
  intro t
  induction t generalizing c l k p H with
  | zero => intro h; omega
  | succ t ih =>
    intro bound
    induction k generalizing p H with
    | zero => exact safe.2.2 _ (.inl rfl) safe.2.1 _ _ _ col g
    | succ k prior =>
      have m := (List.getElem?_eq_some_iff.mp g).choose
      obtain ⟨p',K,d⟩ : ∃ u J, l[k]? = some (u,J) := ⟨_,_,List.getElem?_eq_getElem (by omega)⟩
      have fp := prior d
      have route := adjacent v col d g
      clear g
      induction route with
      | refl => exact fp
      | @tail x y _ edge old =>
        obtain ⟨o,h,r⟩ := edge
        rcases old with rfl|above
        · rw [safe.1] at h
          cases h
          rw [answer_eq,r] at z
          contradiction
        have hi := ColAddr.resolve_num h
        have next : Guard E a b o := by
          refine ⟨(ColAddr.resolve_of_resolve_lt h (ab.trans_le above)).trans safe.1,hi.symm ▸ above,?_⟩
          rintro u (rfl|e)
          · exact safe.2.2 _ (.inr (by rwa [hi]))
          exact safe.2.2 _ (.inr ((ColAddr.resolve_of_resolve_lt h
            ((ColAddr.resolve_lt e).trans_eq hi)).symm.trans e))
        obtain ⟨B,hB⟩ := Option.isSome_iff_exists.mp (Closure.onStack_colAt (by rw [col]; rfl)
          ((ColAddr.resolve_spec ..).mp h).1)
        obtain ⟨F,step⟩ := resp_eq_some.mp r
        rw [hB,Option.getD_some] at step
        exact ih next hB step (lt_of_lt_of_le (by rw [hi]; exact ColAddr.resolve_lt h)
          (Nat.le_of_lt_succ bound))

theorem insideGuard (v : InL E) {e : EntryAddr} (h : Guard E a b e.col) (inc : e.Contains c) :
    Guard E a b c := by
  have host := EntryAddr.resolve_host inc
  refine ⟨(ColAddr.resolve_of_resolve_lt host (ColAddr.resolve_lt h.1)).symm.trans h.1,
    h.2.1.trans (ColAddr.resolve_lt host).le,?_⟩
  intro o pos hi L q J read first
  have under (i : e.Contains o) := Or.inr (h.2.1.trans (R5TRNeighbors.Native.floorAt v i read first))
    (a:=q = number a)
  rcases pos with rfl|res
  · exact under inc
  rcases lt_trichotomy (o.num 0) (e.col.num 0) with l|eq|r
  · exact h.2.2 _ (.inr ((ColAddr.resolve_of_resolve_lt host l).trans res)) hi _ _ _ read first
  · rw [eq,host] at res
    cases res; exact h.2.2 _ (.inl rfl) hi _ _ _ read first
  exact under (EntryAddr.contains_of_resolve inc res r)

theorem safeRow {c : ColAddr} {l : Column} (v : InL E) (z : answer (enc E) a = none) (ab : number a < b)
    (safe : Guard E a b c) (col : E.colAt c = some l) {n : ℕ}
    (m : n+2 ∈ (tapes (Encodable.encode (R4Validity.col l))).2) :
    n = number a + 1 ∨ b < n := by
  simp only [spooled,R4Validity.entries,spool,List.mem_flatMap,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at m
  obtain ⟨t,tin,w⟩ := m
  obtain ⟨⟨p,K⟩,mem,rfl⟩ := List.mem_map.mp tin
  obtain ⟨j,g⟩ := List.mem_iff_getElem?.mp mem
  rcases w with (h|w)|h
  · have eq : n = p + 1 := Nat.add_right_cancel h
    have bound := parentsSafe v z ab safe col g
    omega
  · let d : EntryAddr := ⟨c,j⟩
    have hs : E.heightAt d = some K := by rw [Tree.heightAt,Tree.entryAt,col,Option.bind_some,g]; rfl
    rw [R4Validity.cell,flatten,R4Validity.columns,flat,List.mem_flatMap] at w
    obtain ⟨C,h,u⟩ := w
    obtain ⟨B,Bin,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,ci⟩ := List.mem_iff_getElem?.mp Bin
    have r : E.colAt (R5TRNeighbors.Native.atCol d i) = some B := by
      rw [Tree.colAt,Tree.forestAt_heightPath,hs]; exact ci
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at u
    exact safeRow (c:=R5TRNeighbors.Native.atCol d i) (l:=B) v z ab (insideGuard v (e:=d) safe (List.prefix_refl _)) r
      ((u.resolve_right (by omega)).resolve_left (by omega))
  omega
termination_by sizeOf l
decreasing_by
  have one := List.sizeOf_lt_of_mem mem
  have two := List.sizeOf_lt_of_mem Bin
  cases K
  simp [Tree.cols] at one two ⊢
  omega

theorem levelGuard (v : InL E) (slot : E.forestAt a.1 = some F) {i j : ℕ}
    (u : a.2 < i) (l : i ≤ j) (r : j < endOf (enc F) i) (len : i < (enc F).columns.length)
    (head : R5TRSplit.lead (R5TRSplit.source (enc F) i) = number a+1) :
    Guard E a ((atLevel a i).num 0) (atLevel a j) := by
  have p (k : ℕ) (left : i ≤ k) (right : k ≤ j) :
      ∀ L q J, E.colAt (atLevel a k) = some L → L[0]? = some (q,J) → q = number a ∨
        (atLevel a i).num 0 ≤ q := by
    intro L q J col h
    have e := parent slot (i:=k) ((right.trans_lt r).trans_le
      (not_lt.mp (R5TRLastWord.fence _ _ _ k len).2.1))
    rw [parents,col,Option.getD_some,List.getElem?_map,h,Option.map_some,Option.map_some,Option.getD_some] at e
    rcases left.eq_or_lt with rfl|lt
    · exact .inl (Nat.succ.inj (e.trans head))
    have w := (inBody (a:=(a.1,i)) v slot len lt (right.trans_lt r)).1
    rw [←e] at w
    exact .inr (Nat.le_of_succ_le_succ w)
  refine ⟨R5TRClosed.Range.resolve a (u.trans_le l),by simp [ColAddr.num,l],?_⟩
  rintro o (rfl|res) low
  · exact p _ l le_rfl
  have hi := ColAddr.resolve_lt res
  let k := o.num 0 - (atLevel a 0).num 0
  have e : i ≤ k ∧ k < j ∧ (atLevel a k).num 0 = o.num 0 := by
    simp only [k,ColAddr.num] at low hi ⊢; omega
  rw [←e.2.2,R5TRClosed.Range.resolve a e.2.1] at res
  exact (Option.some.inj res) ▸ p k e.1 e.2.1.le
end R5TRClosedKeys.Native
