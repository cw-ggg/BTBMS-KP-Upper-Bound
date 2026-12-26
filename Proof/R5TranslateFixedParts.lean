import R5TranslateNumberConcrete
import R5TranslateAtoms

/-! 同一检查器的五次固定号复核。图号与裸代码号分别处理。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5TranslateFixed
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Calibration
open R5AdmissibleModel R5UpperKB R5UpperKB.Machine R5UpperTranslation R5TranslateNumber
open R5TranslateImp (runs Correct)
open R5TranslateSymbols (P patch still kept correct Hit Reserved)
open R5UpperChecker (checker)
open Nat.Partrec (Code)
noncomputable section

theorem graphNS {c : Code} (a : NoSearch c) : NoSearch (Raw.runCode c) :=
  ⟨by repeat' constructor,⟨a,trivial⟩,trivial⟩

def Five (k : ℕ) := k = lessIndex ∨ k = Raw.zeroIndex ∨ k = Raw.lookupIndex ∨
  k = Raw.runIndex PA.add ∨ k = Raw.runIndex PA.mul

def adjust (C : Parts checker) : Parts checker := { C with fuel := (
  patch (patch (patch (patch (patch C.fuel Raw.order_noSearch) (graphNS (c:=.zero) trivial))
    (graphNS Raw.lookupCode_pr)) (graphNS PA.add_pr)) (graphNS PA.mul_pr)) }

def program := adjust R5TranslateProgram.program

variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L)) (C : Parts checker)

theorem standard (e x y t : ℕ) : Yes RawModel.standardModel (adjust C) e x y t ↔
    Yes RawModel.standardModel C e x y t :=
  (yes_std _ _ _ _ _).trans (yes_std _ _ _ _ _).symm

theorem checks (h : N L) : Accepted L program h ↔ R5TranslateEnd.Strict R h ∧
    R5TranslateExpand.Selected R h ∧ R5TranslateVerified.Tests R h := by
  have e : program.head = R5TranslateProgram.program.head := rfl
  unfold Accepted
  rw [e]
  exact R5TranslateProgram.checks R h

theorem hit (k x y : N L) : runs (Fuel C) k x y ↔ ∃ t, Hit R C.fuel k x y t := by
  simp only [Hit,pair_eq L R]; rfl

theorem outside {k : N L} (a : ∀ j, Five j → k ≠ num R j) (x y t : N L) :
    Yes R (adjust C) k x y t ↔ Yes R C k x y t :=
  (kept R _ (graphNS PA.mul_pr) (a _ (.inr (.inr (.inr (.inr rfl))))) x y t).trans
  ((kept R _ (graphNS PA.add_pr) (a _ (.inr (.inr (.inr (.inl rfl))))) x y t).trans
  ((kept R _ (graphNS Raw.lookupCode_pr) (a _ (.inr (.inr (.inl rfl)))) x y t).trans
  ((kept R _ (graphNS (c:=.zero) trivial) (a _ (.inr (.inl rfl))) x y t).trans
   (kept R C.fuel Raw.order_noSearch (a _ (.inl rfl)) x y t))))

theorem five {j : ℕ} (a : Five j) : Agrees R (adjust C) j := by
  funext x y
  apply propext
  rw [hit R]
  rcases a with rfl|rfl|rfl|rfl|rfl
  · exact still R _ (still R _ (still R _ (still R _ (correct R C.fuel Raw.order_noSearch x y))))
  · exact still R _ (still R _ (still R _ (correct R _ (graphNS (c:=.zero) trivial) x y)))
  · exact still R _ (still R _ (correct R _ (graphNS Raw.lookupCode_pr) x y))
  · exact still R _ (correct R _ (graphNS PA.add_pr) x y)
  exact correct R _ (graphNS PA.mul_pr) x y

theorem retain {j : ℕ} (a : Agrees R C j) : Agrees R (adjust C) j := by
  funext x y
  apply propext
  rw [hit R]
  exact still R _ (still R _ (still R _ (still R _ (still R _
    ((hit R C _ x y).symm.trans (by rw [show _ = E L j from a]))))))

theorem stable : (∀ k : N L, runs (Fuel (adjust C)) k = runs (Fuel C) k) ↔
    ∀ j, Five j → Agrees R C j := by
  constructor
  · intro a j e
    unfold R5TranslateNumber.Agrees; rw [← a]; exact five R C e
  intro a k
  by_cases h : ∃ j, Five j ∧ k = num R j
  · obtain ⟨j,v,rfl⟩ := h
    exact Eq.trans (five R C v) (Eq.symm (a j v))
  funext x y
  apply propext
  rw [hit R,hit R]
  exact exists_congr (outside R C (fun _ v e => h ⟨_,v,e⟩) x y)

structure Spec : Prop where
  reserved : Correct R (Fuel C)
  five : ∀ j, Five j → Agrees R C j

theorem adjusted (a : Correct R (Fuel C)) : Spec R (adjust C) := by
  refine ⟨fun i m x y => ?_,fun _ => five R C⟩
  have v : Agrees R C i := funext fun u => funext fun w => propext (a i m u w)
  rw [show _ = E L i from retain R C v]

theorem spec : Spec R program := adjusted R R5TranslateProgram.program (R5TranslateSymbols.correct_P R)

theorem of_all (a : ∀ i, Agrees R C i) : Spec R C := by
  refine ⟨fun i _ x y => ?_,fun i _ => a i⟩
  rw [show _ = E L i from a i]

theorem old : Spec R P ↔ Arithmetic R := by
  constructor
  · intro a
    exact ⟨a.five _ (.inl rfl),a.five _ (.inr (.inl rfl)),a.five _ (.inr (.inr (.inl rfl))),
      a.five _ (.inr (.inr (.inr (.inl rfl)))),a.five _ (.inr (.inr (.inr (.inr rfl))))⟩
  intro a
  refine ⟨R5TranslateSymbols.correct_P R,?_⟩
  rintro _ (rfl|rfl|rfl|rfl|rfl)
  · exact a.less
  · exact a.zero
  · exact a.lookup
  · exact a.add
  exact a.mul

variable {R C}

theorem Spec.agree (a : Spec R C) {j : ℕ} (m : Reserved j) : Agrees R C j :=
  funext fun x => funext fun y => propext (a.reserved j m x y)

theorem Spec.values (a : Spec R C) (x y : N L) :
    (runs (Fuel C) (num R lessIndex) x y ↔ x < y) ∧
    (runs (Fuel C) (num R Raw.zeroIndex) x y ↔ y = R.zero) ∧
    (runs (Fuel C) (num R Raw.lookupIndex) x y ↔ y = R.lookup x) ∧
    (runs (Fuel C) (num R (Raw.runIndex PA.add)) x y ↔
      y = (PA.numbers R.toRaw).plus (R.left x) (R.right x)) ∧
    (runs (Fuel C) (num R (Raw.runIndex PA.mul)) x y ↔
      y = (PA.numbers R.toRaw).times (R.left x) (R.right x)) := by
  have f := a.five
  unfold R5TranslateNumber.Agrees at f
  rw [f _ (.inl rfl),f _ (.inr (.inl rfl)),f _ (.inr (.inr (.inl rfl))),
    f _ (.inr (.inr (.inr (.inl rfl)))),f _ (.inr (.inr (.inr (.inr rfl)))),R.graph,R.graph]
  have j := (PA.numbers R.toRaw).add_eval (R.left x) (R.right x)
  have m := (PA.numbers R.toRaw).mul_eval (R.left x) (R.right x)
  rw [R.pair_unpair] at j m
  exact ⟨by rw [R.less],R.zero_graph _ _,R.lookup_graph _ _,⟨fun h => R.functional _ _ _ _ h j,fun h => h.symm ▸ j⟩,
    ⟨fun h => R.functional _ _ _ _ h m,fun h => h.symm ▸ m⟩⟩

theorem Spec.core (a : Spec R C) : Core R C := by
  have f (i) (r : Reserved i) := a.agree r
  refine ⟨f _ (.inl rfl),f _ (.inr (.inl rfl)),?_,?_,(a.five _ (.inl rfl))⟩
  · intro x y
    have z := (a.five _ (.inr (.inl rfl)))
    unfold R5TranslateNumber.Agrees Raw.zeroIndex at z
    change graph R C (num R (indexOf .zero)) x y ↔ _
    rw [R5TranslateNumber.graph,graph_num,z]; exact R.zero_graph _ _
  intro x y
  change graph R C (num R (indexOf .succ)) x y ↔ _
  rw [R5TranslateNumber.graph,graph_num]
  exact (a.reserved _ (.inr (.inr rfl)) x y).trans (R.succ_graph _ _)

theorem Spec.fixed (a : Spec R C) :
    Form.Matches R C (inductionOn lessIndex) ∧ Form.Matches R C (liftF PA.axiomPair) ∧
    Form.Matches R C (liftF RawSyntax.order) ∧ Form.Matches R C (liftF RawSyntax.coding) := by
  have k := a.core
  have less := (a.five _ (.inl rfl))
  have l := k.left
  have r := k.right
  have z := (a.five _ (.inr (.inl rfl)))
  have u := (a.five _ (.inr (.inr (.inl rfl))))
  have j := (a.five _ (.inr (.inr (.inr (.inl rfl)))))
  have m := (a.five _ (.inr (.inr (.inr (.inr rfl)))))
  have h : Agrees R C Raw.succIndex := a.agree (.inr (.inr rfl))
  unfold R5TranslateNumber.Agrees at less l r z u j m h
  unfold Raw.succIndex at h
  unfold Raw.zeroIndex at z
  unfold Raw.lookupIndex at u
  unfold Raw.fstIndex at l
  unfold Raw.sndIndex at r
  simp only [Form.Matches,inductionOn,Formula.allSet,Formula.all,Formula.imp,PA.axiomPair,
    RawSyntax.order,RawSyntax.coding,RawSyntax.pair,RawSyntax.call,RawSyntax.run,RawSyntax.lt,
    Transfer.all',Transfer.alt,Transfer.arr,Transfer.iff',liftF,less,l,r,z,h,u,j,m,true_and]

end
end R5TranslateFixed
