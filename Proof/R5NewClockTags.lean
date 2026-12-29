import R5NewClockAtoms

/-! 原受检头使用的三类带标签个体域。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)

structure Tags (B : Bool → Obj D) (V : Obj D → Obj D → Obj D → Prop) (t : Obj D) where
  N : M.N → Obj D
  X : A.view.R → Obj D
  Y : A.view.F → Obj D
  inj : Function.Injective N
  injX : Function.Injective X
  injY : Function.Injective Y
  num_in : ∀ i, mem (N i) (B false)
  real : ∀ r, mem (X r) (B false)
  family : ∀ f, A.region t f → mem (Y f) (B false)
  localN : LocalRelation W (fun a b => ∃ i, a = natObj D i ∧ b = N i)
  localX : LocalRelation W (fun a b => ∃ r, a = r.val ∧ b = X r)
  localY : LocalRelation W (fun a b => ∃ f, A.region t f ∧ a = f.val ∧ b = Y f)
  gateN : ∀ z, mem z (B false) → (V (natObj D (num R 0)) z z ↔ ∃ i, z = N i)
  gateX : ∀ z, mem z (B false) → (V (natObj D (num R 1)) z z ↔ ∃ r, z = X r)
  gateY : ∀ z, mem z (B false) → (V (natObj D (num R 2)) z z ↔ ∃ f, A.region t f ∧ z = Y f)
  member : ∀ i r, V (natObj D (num R 3)) (N i) (X r) ↔ mem (natObj D i) r.val
  upper : ∀ r f, A.region t f → (V (natObj D (num R 4)) (X r) (Y f) ↔ mem r.val f.val)
  run : ∀ k i j, V (natObj D (R5TranslateEnd.mark R k)) (N i) (N j) ↔
    ∃ b, R5UpperKB.Machine.Yes R R5TranslateEval.P k i j b

/-- 个体域由标签组给出，二阶变量采用工作域中所有实数。 -/
def domains (u : Obj D) (b : Bool) := if b then A.set else u

/-- 原子组的具体存在目标。允许其在更强的运行律下另给一个版本。 -/
def Interpreted (t : Obj D) := ∃ u V, W.has u ∧ LocalRow W V ∧ Nonempty (Tags R A (domains A u) V t)

end R5NewClock.Proof
