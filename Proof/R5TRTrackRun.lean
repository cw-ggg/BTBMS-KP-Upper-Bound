import R5TRTrackOps
set_option autoImplicit false
namespace R5TRTrack
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open Primrec (fst snd const)
open TBMSY.BTBMS.NER.Raw (Focus locate above run splice loop replace retain insertHigh raised)
open scoped R5KProgram
open R5KProgram (pr_run pr_splice pr_loop pr_insert pr_replace pr_retain)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000



section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def BaseCase (k p n : N) : Prop :=
  exec R k R.zero n = R.S R.zero ∧ mark R k R.zero = R.zero ∧
  exec R k (sn R p R.zero) n = R.S p ∧ mark R k (sn R p R.zero) = R.zero
end

theorem baseCase {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (k p n : M.N) : BaseCase R k p n := by
  have tr := transfer facts R (P := fun B z => BaseCase B
      (B.left z)
      (B.left (B.right z))
      (B.right (B.right z)))
    (by unfold BaseCase; track_pr) (by
    intro z
    unfold BaseCase
    try dsimp only
    simp only [exec,mark,sn]
    action_std
    simp only [run,locate,encode_some,encode_ofNat]; trivial)
    (R.pair k (R.pair p n))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def SpecialCopies (c v h n : N) : Prop :=
  repeatAt R c v h R.zero = c ∧
  repeatAt R c v h (R.S n) = cs R (repeatAt R c v h n) v h
end

theorem specialCopies {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (c v h n : M.N) : SpecialCopies R c v h n := by
  have tr := transfer facts R (P := fun B z => SpecialCopies B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.right (B.right (B.right z))))
    (by unfold SpecialCopies; track_pr) (by
    intro z
    unfold SpecialCopies
    try dsimp only
    simp only [repeatAt,cs,sn]
    action_std
    rw [copies_next,col_code,encode_ofNat]
    exact ⟨encode_ofNat (α := Column) _,rfl⟩)
    (R.pair c (R.pair v (R.pair h n)))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Terminal (k p c v h n : N) : Prop :=
  let t := pos R k p
  let x := sn R p (cs R c v h)
  let sp := R.zero < k ∧ c = R.zero ∧ h = R.zero ∧ v = k
  mark R t h = R.zero →
    exec R k x n = joinAt R k x v t c R.zero n ∧
    (sp → mark R k x = marked R v t c R.zero true) ∧
    (¬sp → mark R k x = marked R v t c R.zero false)
end

theorem terminal {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (k p c v h n : M.N) : Terminal R k p c v h n := by
  have tr := transfer facts R (P := fun B z => Terminal B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.left (B.right (B.right (B.right z))))
      (B.left (B.right (B.right (B.right (B.right z)))))
      (B.right (B.right (B.right (B.right (B.right z))))))
    (by unfold Terminal; track_pr) (by
    intro z
    unfold Terminal
    try dsimp only
    simp only [exec,mark,pos,sn,cs,joinAt,fields,marked]
    action_std
    intro e
    simp only [run,locate,e,focus]
    constructor
    · trivial
    · rw [col_nil (U.left (U.right (U.right z))),expr_nil (U.left (U.right (U.right (U.right (U.right z)))))]
      simp)
    (R.pair k (R.pair p (R.pair c (R.pair v (R.pair h n)))))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Special (k p c v h n r t b : N) : Prop :=
  let i := pos R k p
  let x := sn R p (cs R c v h)
  let copy := program pr_trunc R h
  mark R i h = marked R r t b R.zero true →
    mark R k x = marked R r t b (R.S R.zero) true ∧
    (c = R.zero → exec R k x n = R.S (sn R p (repeatAt R c v copy (R.S n)))) ∧
    (¬c = R.zero → exec R k x n = R.S (sn R p (repeatAt R c v copy n)))
end

theorem special {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (k p c v h n r t b : M.N) : Special R k p c v h n r t b := by
  have tr := transfer facts R (P := fun B z => Special B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.left (B.right (B.right (B.right z))))
      (B.left (B.right (B.right (B.right (B.right z)))))
      (B.left (B.right (B.right (B.right (B.right (B.right z))))))
      (B.left (B.right (B.right (B.right (B.right (B.right (B.right z)))))))
      (B.left (B.right (B.right (B.right (B.right (B.right (B.right (B.right z))))))))
      (B.right (B.right (B.right (B.right (B.right (B.right (B.right (B.right z)))))))))
    (by unfold Special; track_pr) (by
    intro z
    unfold Special
    try dsimp only
    simp only [exec,mark,pos,cs,sn,marked,repeatAt]
    action_std
    intro e
    rw [col_nil (U.left (U.right (U.right z)))]
    simp only [run,locate,e,above,if_true,and_self,encode_some,expr_code,encode_ofNat,
      copies]
    split_ifs <;> simp_all)
    (R.pair k (R.pair p (R.pair c (R.pair v (R.pair h (R.pair n (R.pair r (R.pair t b))))))))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Ordinary (k p c v h n r t b l : N) : Prop :=
  let i := pos R k p
  let x := sn R p (cs R c v h)
  mark R i h = marked R r t b l false →
    mark R k x = marked R r t b (R.S l) false ∧
    (¬i < r → exec R k x n = joinAt R k x r t b (R.S l) n)
end

theorem ordinary {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (k p c v h n r t b l : M.N) : Ordinary R k p c v h n r t b l := by
  have tr := transfer facts R (P := fun B z => Ordinary B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.left (B.right (B.right (B.right z))))
      (B.left (B.right (B.right (B.right (B.right z)))))
      (B.left (B.right (B.right (B.right (B.right (B.right z))))))
      (B.left (B.right (B.right (B.right (B.right (B.right (B.right z)))))))
      (B.left (B.right (B.right (B.right (B.right (B.right (B.right (B.right z))))))))
      (B.left (B.right (B.right (B.right (B.right (B.right (B.right (B.right (B.right z)))))))))
      (B.right (B.right (B.right (B.right (B.right (B.right (B.right (B.right (B.right z))))))))))
    (by unfold Ordinary; track_pr) (by
    intro z
    unfold Ordinary
    try dsimp only
    simp only [exec,mark,pos,cs,sn,marked,joinAt,fields]
    action_std
    intro e
    simp only [run,locate,e,focus,above]
    exact ⟨trivial,fun h => by simp only [Bool.false_eq_true,false_and,false_or,if_false,h]⟩)
    (R.pair k (R.pair p (R.pair c (R.pair v (R.pair h (R.pair n (R.pair r (R.pair t (R.pair b l)))))))))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Descend (k p c v h n r t b l y : N) : Prop :=
  let i := pos R k p
  let x := sn R p (cs R c v h)
  let more := exec R i h n
  let out := exec R k x n
  ((mark R i h = marked R r t b l false ∧ i < r) ∨
    (mark R i h = marked R r t b l true ∧ ¬l = R.zero)) →
    (more = R.zero → out = R.zero) ∧
    (more = R.S y → out = R.S (sn R p (cs R c v y))) ∧
    (mark R i h = marked R r t b l true → mark R k x = marked R r t b (R.S l) true)
end

theorem descend {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    (facts : Facts M) (k p c v h n r t b l y : M.N) : Descend R k p c v h n r t b l y := by
  have tr := transfer facts R (P := fun B z => Descend B
      (B.left z)
      (B.left (B.right z))
      (B.left (B.right (B.right z)))
      (B.left (B.right (B.right (B.right z))))
      (B.left (B.right (B.right (B.right (B.right z)))))
      (B.left (B.right (B.right (B.right (B.right (B.right z))))))
      (B.left (B.right (B.right (B.right (B.right (B.right (B.right z)))))))
      (B.left (B.right (B.right (B.right (B.right (B.right (B.right (B.right z))))))))
      (B.left (B.right (B.right (B.right (B.right (B.right (B.right (B.right (B.right z)))))))))
      (B.left (B.right (B.right (B.right (B.right (B.right (B.right (B.right (B.right (B.right z))))))))))
      (B.right (B.right (B.right (B.right (B.right (B.right (B.right (B.right (B.right (B.right z)))))))))))
    (by unfold Descend; track_pr) (by
    intro z
    unfold Descend
    try dsimp only
    simp only [exec,mark,pos,cs,sn,marked]
    action_std
    simp only [some_iff,expr_snoc,col_snoc]
    rintro (⟨e,d⟩|⟨e,d⟩) <;> simp only [run,locate,e,above,d] <;>
      refine ⟨fun u => ?_,fun u => ?_,?_⟩ <;> first | rw [u]; rfl | simp)
    (R.pair k (R.pair p (R.pair c (R.pair v (R.pair h (R.pair n (R.pair r (R.pair t (R.pair b (R.pair l y))))))))))
  simp only [R.left_pair,R.right_pair] at tr
  exact tr

end
end R5TRTrack
