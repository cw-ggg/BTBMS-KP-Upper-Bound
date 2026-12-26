import R5TRNeighborsRead
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 3000
namespace R5TRNeighbors
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRRegistration R5TRNest
open R4Validity (enc)
open TBMS.Native (Expr)
noncomputable section
open R5UpperKernel (weakIndex weak_test)
open R5TRSplit (raw owner)
open R5TRReadback (tapes)

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (B : RawModel W)

def Probe (x D L j k H t n i : N) := ans B x (node B D B.zero) = B.zero →
  cell B x (node B D L) j k H → raw B H t = B.S (B.S n) → n < owner B (node B D L) →
  (i < L → LinkAt B x D i) → i < L ∧ n = B.S (idAt B D i) ∧ seekAt B D L i
end

theorem probeStd {E : BTBMS.Forest} (v : BTBMS.Scan.InL E) (D L j k H t n : ℕ) :
    ∃ i, Probe U (encode (enc E)) D L j k H t n i := by
  let d (i : ℕ) := ofNat Addr (node U D i)
  have a : ∃ i, answer (enc E) (d 0) = none → slot (enc E) (d L,j) = some (k,ofNat Expr H) →
      (tapes H).1[t]?.getD 0 = n+2 → n < number (d L) + 1 → (i < L → Good E d i) →
      i < L ∧ n = number (d i) + 1 ∧ resolve (d L) (number (d i)) = some (d i) := by
    by_cases ok : ∀ i, i < L → Good E d i
    · by_cases z : answer (enc E) (d 0) = none ∧ slot (enc E) (d L,j) = some (k,ofNat Expr H) ∧
          (tapes H).1[t]?.getD 0 = n+2 ∧ n < number (d L) + 1
      · obtain ⟨z,h,g,l⟩ := z
        rw [slot_enc,Option.map_eq_some_iff] at h
        obtain ⟨⟨p,F⟩,he,e⟩ := h
        have eq : encode (enc F) = H := (congrArg encode (show enc F = ofNat Expr H from
          congrArg Prod.snd e)).trans (encode_ofNat _)
        have m : n+2 ∈ (tapes (encode (enc F))).1 := by
          rw [eq]
          cases b : (tapes H).1[t]? with
          | none => rw [b] at g; cases g
          | some y => rw [b] at g; exact g ▸ List.mem_of_getElem? b
        have f : E.heightAt (Native.site d L j) = some F := by rw [BTBMS.Tree.heightAt,he]; rfl
        obtain ⟨p,rfl,s⟩ := Native.readTape v z ok F (List.prefix_refl _) f m
        obtain ⟨i,b,rfl,r⟩ := s.resolve_left (by omega)
        exact ⟨i,fun _ _ _ _ _ => ⟨b,rfl,r⟩⟩
      exact ⟨0,fun a b c d => (z ⟨a,b,c,d⟩).elim⟩
    obtain ⟨i,r⟩ := not_forall.mp ok
    exact ⟨i,fun _ _ _ _ b => (r b).elim⟩
  obtain ⟨i,g⟩ := a
  refine ⟨i,?_⟩
  unfold Probe cell raw owner LinkAt seekAt idAt ans
  track_std
  simp only [some_iff,prod_std,ofNat_nat,encode_nat]
  have none (o : Option ℕ) : encode o = 0 ↔ o = none := @encode_injective _ _ |>.eq_iff (a:=o) (b:=none)
  rw [none]
  exact g

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}

theorem inspectOld (facts : Facts M) {x : M.N} (valid : Valid R x) (D L j k H t n : M.N) :
    ∃ i, Probe R x D L j k H t n i := by
  obtain ⟨a,u,rfl⟩ := valid
  let root := Raw.PR.id.left.left
  let law := (root.rel root weak_test.1).imp (show Raw.PRPred (fun B z =>
    let d := B.right (B.left z)
    let h := B.left d
    let e := B.right d
    Probe B (program state_pr B (B.left (B.left z))) (B.left (B.left h)) (B.right (B.left h))
      (B.left (B.right h)) (B.right (B.right h)) (B.left e) (B.left (B.right e))
      (B.right (B.right e)) (B.right z)) from by
        dsimp only
        unfold Probe cell LinkAt seekAt idAt ans node
        repeat' first
          | apply Raw.PR.lookup | apply Raw.PRPred.and | apply Raw.PRPred.imp
          | apply Raw.PR.eq | apply Raw.PR.lt | apply program_app
          | apply Raw.PR.pair | apply Raw.PR.succ | apply Raw.PR.left | apply Raw.PR.right
          | exact Raw.PR.zero | exact Raw.PR.id)
  have g := transferEx facts R law (by
    intro y
    simp only [lPair,rPair,weak_test.exact]
    by_cases ok : weak (U.left y) (U.left y)
    · obtain ⟨E,_,he,_,_⟩ := ok
      rw [program_std,ofNat_nat,encode_nat,readState he]
      let b := U.left (U.right y)
      let c := U.right (U.right y)
      obtain ⟨i,r⟩ := probeStd (BTBMS.Closure.std_inL ((R4Forest.Histories.represented _).mpr ⟨_,he⟩))
        (U.left (U.left b)) (U.right (U.left b)) (U.left (U.right b)) (U.right (U.right b))
        (U.left c) (U.left (U.right c)) (U.right (U.right c))
      exact ⟨i,fun _ => r⟩
    exact ⟨0,fun e => (ok e).elim⟩) (R.pair a (R.pair (R.pair (R.pair D L) (R.pair j k))
      (R.pair H (R.pair t n))))
  obtain ⟨i,v⟩ := g
  simp only [R.left_pair,R.right_pair] at v
  exact ⟨i,v u⟩

variable {G : Local.Ground M} {m : ℕ} {path : R5TRClock.Path m G} {f : Frame path R}

theorem oldIndex (facts : Facts M) {s L D j k H t n : M.N} {A : M.R} (l : Log f s L D A)
    (v : f.At s (R.M.atIndex D L) j k H) (read : raw R H t = R.S (R.S n))
    (old : n < owner R (R.M.atIndex D L)) :
    ∃ i, i < L ∧ n = owner R (R.M.atIndex D i) ∧
      program pr_resolve R (R.pair (R.M.atIndex D L) (program pr_number R (R.M.atIndex D i))) =
        R.S (R.M.atIndex D i) := by
  obtain ⟨i,u⟩ := inspectOld facts (f.p.valid s) D L j k H t n
  unfold Probe LinkAt seekAt idAt node at u
  simp only [R.get] at u
  obtain ⟨c,a,r⟩ := l.1
  refine ⟨i,u (by rw [R.z]; exact ((readAns facts a).1 r).trans R.z) v read old ?_⟩
  intro lt
  obtain ⟨d,B,w,e,g⟩ := (l.2 i lt).1
  rw [congrFun R.s i]
  exact ⟨(readAns facts w).2 _ _ e,g⟩
end
end R5TRNeighbors
