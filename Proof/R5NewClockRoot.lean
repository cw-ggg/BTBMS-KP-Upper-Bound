import R5NewClock
import R5NewClockBranch
import R5TriUpper

/-! 对原受检实现区分两种情形。反例中的程序对本身超过所有标准数字，
且同一条分支和下降实数属于工作域的三类解释。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
noncomputable section
namespace R5NewClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Double OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap OmegaY.PTO.Sentence
open R5AdmissibleRoot (H full_eq)
open R5UpperKB.Machine (implementation)
open R5TranslateCombined.Eval (checked)
open R5UpperChecker (proofs)
open R5AdmissibleDomain (sizeS standard_valid)
open R5KTruthUpper (upperOrder order_exact)
open R5IblpStations (G Q)
open IBLP IBLP.Shift

abbrev treeOrder := H (implementation checked) (proofs.sound standard_valid)

theorem tree_type : treeOrder.otp = sizeS + 1 :=
  (full_eq _ _).symm.trans order_exact

def Good (M : Model) := Induct (Reals M) (M.pred (indexOf treeOrder.index))

def InternalFailure (N : Model) :=
  ∃ (_ : LinearOrder N.N) (_ : Zero N.N) (U : RawModel N.pred) (f : N.N → N.N),
    Geo.Fn U.M f ∧ Graph (M:=N) f ∧ Through checked U f ∧ BadHead checked U (f U.zero) ∧
    ∀ e, num U.toRaw e < U.right (f U.zero)

variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Obj.Scope D}

theorem internal_failure (m : Numeric M) (t : History.TrueArithmetic M) (v : ¬ Good M)
    (s : Obj.Schemas W 1) (A : Frame W) : InternalFailure A.view := by
  have no : ¬Good A.view := fun i => v (induct_back checked A m s i (proofs.sound standard_valid))
  obtain ⟨l,u,R,f,a,g,p,b⟩ := failure checked A.numeric no
  obtain ⟨B⟩ := ground A
  obtain ⟨P,d,r⟩ := b.2
  exact ⟨l,u,R,f,a,g,p,b,beyond R (nonstandard checked R proofs B (scheme A B s) (hasW A B)
    (truth A t) b.1 d r)⟩

/-- 任何这样的环境模型，其每个一级工作域的每种三类解释都有反例。 -/
def Obstruction := ∃ M : Model, Numeric M ∧ LevelCA M 1 ∧ History.TrueArithmetic M ∧
  (∃ (D : Basis M) (_ : OrderedBasis D) (W : Obj.Scope D) (K : Space D),
    Obj.Prepared W 1 K ∧ Nonempty (Frame W)) ∧
  ∀ (D : Basis M) (_ : OrderedBasis D) (W : Obj.Scope D), Obj.Schemas W 1 →
    ∀ A : Frame W, InternalFailure A.view

/-- 当归纳通过时，同一换码后的呈示兼有大于受检序的型、一级推导和起点缺失。
该呈示也给出可用于一阶底表的逐模型反例排除式。 -/
def Witness := ∃ q : Primitive.Presented, upperOrder.otp < q.otp ∧
  derives (Tagged.T 1) q.declared ∧
  (∀ M : Model, Numeric M → LevelCA M 1 → HasMin M q.declared) ∧
  (∀ M : Model, Numeric M → LevelCA M 1 → ∀ ρ : Env M, (Refutation.prevent q).eval ρ) ∧
  ∃ d, ¬R5TriUpper.start q d ∧ R5TriUpper.B ≤ sizeS ∧ sizeS < R (G d) ∧
    R (G d) ≤ R (expand Q d) ∧ R (expand Q d) < R Q

theorem alternative : Witness ∨ Obstruction := by
  by_cases t : ∀ M : Model, Numeric M → LevelCA M 1 → History.TrueArithmetic M → Good M
  · obtain ⟨q,h,l⟩ := History.discharge (A:=treeOrder) (r:=1) (implementation checked).primitive t
    have a : upperOrder.otp < q.otp := (full_eq _ _).trans_lt l
    have b (M : Model) (m : Numeric M) (v : LevelCA M 1) :=
      ((level_WO 1 q.declared).mp h M m v).2
    obtain ⟨d,u⟩ := R5TriUpper.ceiling (q:=q) h
    exact .inl ⟨q,a,h,b,fun M m v => Refutation.prevent_of (b M m v),d,u,
      R5TriUpper.location a u⟩
  push Not at t
  obtain ⟨M,m,l,t,n⟩ := t
  obtain ⟨a⟩ := Inner.lift_old m l
  obtain ⟨D,u,_,W,K,k⟩ := prepared_arithmetic a l
  exact .inr ⟨M,m,l,t,⟨D,u,W,K,k,chooseFrame k⟩,fun _ _ _ => internal_failure m t n⟩

/-- 取上确界时可能遗留的等号要求真实的非标准程序对。 -/
theorem endpoint : sizeS = R Q → Obstruction := by
  intro p
  rcases alternative with ⟨_,_,_,_,_,_,_,_,l,a,b⟩|h
  · exact ((l.trans_le a).trans b).ne p |>.elim
  exact h

theorem ordinary_alternative : R5TriUpper.B < R Q ∨
    (R5TriUpper.B = sizeS ∧ sizeS = R Q ∧ Obstruction) := by
  rcases bound.lt_or_eq with l|e
  · exact .inl l
  have b : R5TriUpper.B = sizeS := le_antisymm ordinary.1 (spectrum.trans_eq e.symm)
  have s := b.symm.trans e
  exact .inr ⟨b,s,endpoint s⟩

end R5NewClock
