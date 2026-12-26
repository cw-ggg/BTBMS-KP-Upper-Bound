import R5TRCapSupportStack
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5TRCapSupport
open BTBMS BTBMS.Scan R5TRTrack R5TRNest R5TRNeighbors.Native
open R5WCode R5TRSplit R5TRLastWord R5TRReadback Encodable
open R4Validity (enc)
variable {E F : Forest} {a c : ColAddr} {D : ℕ → Addr} {L : ℕ}

abbrev row (a : ColAddr) (i : ℕ) : ColAddr := ⟨a.path,i⟩

theorem sameLevel (v : InL E) {q endAt : ℕ}
    (root : (parents E a)[0]? = some q)
    (high : ∀ i, a.col < i → i < endAt → ∀ l p H, E.colAt (row a i) = some l →
      l[0]? = some (p,H) → q < p) (i : ℕ) (lo : a.col < i) (hi : i < endAt) :
    AboveRoot E a (row a i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have seen : (row a i).resolve 0 (a.num 0) = some a :=
      (ColAddr.resolve_spec ..).mpr ⟨.inr ⟨rfl,lo⟩,rfl⟩
    have prev : ∀ {x o}, (row a i).resolve 0 x = some o → a.num 0 < x → Floor E a o := by
      intro x o h low
      have b := ColAddr.resolve_lt h
      let j := i - ((row a i).num 0 - x)
      have eq : (row a j).num 0 = x := by simp only [j,row,ColAddr.num] at *; omega
      have t : j < i := by simp only [ColAddr.num] at eq low b; omega
      have u : (row a i).resolve 0 x = some (row a j) :=
        (ColAddr.resolve_spec ..).mpr ⟨.inr ⟨rfl,t⟩,eq⟩
      rw [Option.some.inj (h.symm.trans u)]
      exact fun {_ _ _} col get => (ih j t (by simp only [ColAddr.num] at eq low; omega) (t.trans hi)).2.1 col get
    exact ⟨seen,fun col get => crossing v root seen prev col get (high i lo hi _ _ _ col get),prev⟩
theorem readInside (v : InL E) (z : R5TRNest.answer (enc E) (D 0) = none) (chain : ∀ i, i < L → Good E D i)
    {n : ℕ} {e : EntryAddr} (ok : AboveRoot E (address (D L)) e.col) (H : Forest) {d : EntryAddr} (inside : e.heightPath <+: d.heightPath)
    (hs : E.heightAt d = some H) (m : n+2 ∈ (tapes (encode (enc H))).1) :
    ∃ p, n = p+1 ∧ Traced D L p := by
  rw [flatten,R4Validity.columns,flat,List.mem_flatMap] at m
  obtain ⟨c,h,w⟩ := m
  obtain ⟨C,Cin,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,ci⟩ := List.mem_iff_getElem?.mp Cin
  have col : E.colAt (atCol d i) = some C := by rw [Tree.colAt,Tree.forestAt_heightPath,hs]; exact ci
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,spooled,R4Validity.entries,spool,
    List.mem_flatMap] at w
  obtain ⟨t,tin,w⟩ := (w.resolve_right (by omega)).resolve_left (by omega)
  obtain ⟨⟨p,K⟩,mem,rfl⟩ := List.mem_map.mp tin
  obtain ⟨a,g⟩ := List.mem_iff_getElem?.mp mem
  rcases w with (h|w)|h
  · exact ⟨p,Nat.add_right_cancel h,R5TRCapSupport.trace v z chain (inHeight v ok (c:=atCol d i) inside) col g⟩
  · let d' : EntryAddr := ⟨atCol d i,a⟩
    have he : E.heightAt d' = some K := by rw [Tree.heightAt,Tree.entryAt,col,Option.bind_some,g]; rfl
    exact readInside v z chain ok K (d:=d') (inside.trans (List.prefix_append ..)) he w
  omega
termination_by sizeOf H
decreasing_by
  have one := List.sizeOf_lt_of_mem Cin
  have two := List.sizeOf_lt_of_mem mem
  cases H
  simp [Tree.cols] at one two ⊢
  omega

theorem readRow (v : InL E) (z : R5TRNest.answer (enc E) (D 0) = none) (chain : ∀ i, i < L → Good E D i)
    {n : ℕ} {C : Column} (ok : AboveRoot E (address (D L)) c) (col : E.colAt c = some C)
    (m : n+2 ∈ spool (R4Validity.col C).entries) : ∃ p, n = p+1 ∧ Traced D L p := by
  simp only [R4Validity.entries,spool,List.mem_flatMap] at m
  obtain ⟨t,tin,w⟩ := m
  obtain ⟨⟨p,K⟩,mem,rfl⟩ := List.mem_map.mp tin
  obtain ⟨i,g⟩ := List.mem_iff_getElem?.mp mem
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at w
  rcases w with (h|w)|h
  · exact ⟨p,Nat.add_right_cancel h,R5TRCapSupport.trace v z chain ok col g⟩
  · let e : EntryAddr := ⟨c,i⟩
    have u : E.heightAt e = some K := by rw [Tree.heightAt,Tree.entryAt,col,Option.bind_some,g]; rfl
    exact readInside v z chain (e:=e) ok K (List.prefix_refl _) u w
  omega
end R5TRCapSupport
