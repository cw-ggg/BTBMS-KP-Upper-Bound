import R5TRRestoreTape
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 3000
namespace R5TRRestore
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRRegistration R5TRNest
open R4Validity (enc)
open TBMS.Native (Expr)
noncomputable section
open R5UpperKernel (weakIndex weak_test)
open R5TRSplit (raw owner count leftEnd part child readCol)
open R5TRLastWord (cutRoot spliceRoot)
open R5TRReadback (tapes)

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (B : RawModel W)

abbrev cropped (a H r : N) := cutRoot B (readCol B H (leftEnd B a H r)) (program pr_skip B (readCol B H (leftEnd B a H r)))
  (part B H (B.S (leftEnd B a H r)) (leftEnd B a H (B.S r)))

def Probe (x D L a j k H r t n i : N) := ans B x (node B D B.zero) = B.zero →
  cell B x a j k H → r < count B a H → node B D L = child B a j (leftEnd B a H r) →
  raw B (cropped B a H r) t = B.S (B.S n) → n < owner B (node B D L) →
  (i < L → LinkAt B x D i) → i < L ∧ n = B.S (idAt B D i) ∧ seekAt B D L i
end

theorem probeStd {E : BTBMS.Forest} (v : BTBMS.IsStd E) (D L b j k H r t n : ℕ) :
    ∃ i, Probe U (encode (enc E)) D L b j k H r t n i := by
  let d (i : ℕ) := ofNat Addr (node U D i)
  let a := ofNat Addr b
  let F := ofNat Expr H
  let pos := R5TRSplit.place (number a + 1) F
  let C := R5TRSplit.source F (pos r)
  let T := (tapes (encode (spliceRoot C (skip C) (R5TRSplit.portion F (pos r+1) (pos (r+1)))))).1
  let P := answer (enc E) (d 0) = none ∧ slot (enc E) (a,j) = some (k,F) ∧
    r < (R5TRSplit.starts (number a+1) F).length ∧ d L = (heightPath (a,j),pos r) ∧
    T[t]?.getD 0 = n+2 ∧ n < number (d L) + 1
  have aux : ∃ i, P → (i < L → Good E d i) →
      i < L ∧ n = number (d i)+1 ∧ resolve (d L) (number (d i)) = some (d i) := by
    by_cases ok : ∀ i, i < L → Good E d i
    · by_cases h : P
      · obtain ⟨z,h,l,e,g,lt⟩ := h
        have m : n+2 ∈ T := by
          cases b : T[t]? with
          | none => rw [b] at g; cases g
          | some y => rw [b] at g; exact g ▸ List.mem_of_getElem? b
        obtain ⟨p,rfl,s⟩ := Native.full v z ok h l e m
        obtain ⟨i,u,rfl,w⟩ := s.resolve_left (by omega)
        exact ⟨i,fun _ _ => ⟨u,rfl,w⟩⟩
      exact ⟨0,fun a => (h a).elim⟩
    obtain ⟨i,u⟩ := not_forall.mp ok
    exact ⟨i,fun _ w => (u w).elim⟩
  obtain ⟨i,g⟩ := aux
  refine ⟨i,?_⟩
  unfold Probe cell raw owner LinkAt seekAt idAt ans cropped cutRoot child
    count leftEnd R5TRSplit.total R5TRSplit.startAt R5TRSplit.readCol owner part
  track_std
  simp only [some_iff,prod_std,ofNat_nat,encode_nat]
  have none (o : Option ℕ) : encode o = 0 ↔ o = none := @encode_injective _ _ |>.eq_iff (a:=o) (b:=none)
  rw [none]
  intro z h l e m u
  apply g
  refine ⟨z,h,l,?_,m,u⟩
  unfold d
  rw [e]
  simp only [prod_std,ofNat_encode,ofNat_nat]
  rfl

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}

theorem inspectOld (facts : Facts M) {x : M.N} (valid : Valid R x) (D L b j k H r t n : M.N) :
    ∃ i, Probe R x D L b j k H r t n i := by
  obtain ⟨a,u,rfl⟩ := valid
  let root := Raw.PR.id.left.left
  let law := (root.rel root weak_test.1).imp (show Raw.PRPred (fun B z =>
    let d := B.right (B.left z)
    let h := B.left d
    let e := B.right d
    Probe B (program state_pr B (B.left (B.left z))) (B.left (B.left h)) (B.right (B.left h))
      (B.left (B.right h)) (B.right (B.right h)) (B.left (B.left e)) (B.right (B.left e)) (B.left (B.right e)) (B.left (B.right (B.right e)))
      (B.right (B.right (B.right e))) (B.right z)) from by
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
      obtain ⟨i,r⟩ := probeStd (((R4Forest.Histories.represented _).mpr ⟨_,he⟩))
        (U.left (U.left b)) (U.right (U.left b)) (U.left (U.right b)) (U.right (U.right b))
        (U.left (U.left c)) (U.right (U.left c)) (U.left (U.right c)) (U.left (U.right (U.right c)))
        (U.right (U.right (U.right c)))
      exact ⟨i,fun _ => r⟩
    exact ⟨0,fun e => (ok e).elim⟩) (R.pair a (R.pair (R.pair (R.pair D L) (R.pair b j))
      (R.pair (R.pair k H) (R.pair r (R.pair t n)))))
  obtain ⟨i,v⟩ := g
  simp only [R.left_pair,R.right_pair] at v
  exact ⟨i,v u⟩

variable {G : Local.Ground M} {m : ℕ} {path : R5TRClock.Path m G} {f : Frame path R}

theorem childIndex (facts : Facts M) {s L D b j k H r t n : M.N} {A : M.R} (l : Log f s L D A)
    (v : f.At s b j k H) (lt : r < count R b H)
    (eq : R.M.atIndex D L = R5TRSplit.addrAt R b j H r) (read : raw R (cropped R b H r) t = R.S (R.S n))
    (old : n < owner R (R.M.atIndex D L)) :
    ∃ i, i < L ∧ n = owner R (R.M.atIndex D i) ∧
      program pr_resolve R (R.pair (R.M.atIndex D L) (program pr_number R (R.M.atIndex D i))) =
        R.S (R.M.atIndex D i) := by
  obtain ⟨i,u⟩ := inspectOld facts (f.p.valid s) D L b j k H r t n
  unfold Probe LinkAt seekAt idAt node at u
  simp only [R.get] at u
  obtain ⟨c,a,r⟩ := l.1
  refine ⟨i,u (by rw [R.z]; exact ((readAns facts a).1 r).trans R.z) v lt eq read old ?_⟩
  intro lt
  obtain ⟨d,B,w,e,g⟩ := (l.2 i lt).1
  rw [congrFun R.s i]
  exact ⟨(readAns facts w).2 _ _ e,g⟩
end
end R5TRRestore
