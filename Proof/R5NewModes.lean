import R5NewModesCA

/-! 从原模式和同一真表的固定、矩阵读值推出时钟模式。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Low
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation R5TranslateVerified
open R5TranslateLow
open R5UpperChecker (emit put)
open GapStudy.RealClock.Syntax (clock cut edge)
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {t : Obj D}
    {L : Obj D → Obj D → Prop} {y g u v : Obj D} {p q x i : M.N}
variable {R} (P : Pool W B F)
    (E : Equations R (Pool.domain F) g (atoms R A B F V L) (Pool.change B F))
    (T : Tags R A B V t)
variable (H : Ground A.view) {b : M.N}
include P E T H

theorem solve (m : mem y (Pool.domain F)) (r : ClockRead T H F g b y)
    (a : Pieces T H F g b y) (h : Sat D g (code R (e₀ R b) (pre R)) y) :
    Sat D g (solveCode R b) y := by
  obtain ⟨I,J,c,q⟩ := a h
  obtain ⟨Q,recur,read⟩ := r
  obtain ⟨f,d,step⟩ := recur I J c
  obtain ⟨u,w⟩ : ∃ u, Write B F y (Fname R b) (T.Y f) u :=
    P.write m (nat_mem D _) (T.family f d)
  refine (sat_top P E T m).mpr ⟨f,d,u,w,(sat_real P E T w.1).mpr ?_⟩
  intro i z j
  apply (sat_imp E j.1).mpr
  intro gateValue
  obtain ⟨inside,rest⟩ := q f d u w i z j gateValue
  obtain ⟨a,da,prior,answer⟩ := step i inside
  obtain ⟨v,k⟩ : ∃ v, Write B F z (Hname R b) (T.Y a) v :=
    P.write j.1 (nat_mem D _) (T.family a da)
  obtain ⟨pastValue,edgeValue⟩ := rest a da prior v k
  refine (sat_top P E T j.1).mpr ⟨a,da,v,k,(sat_con E k.1).mpr
    ⟨pastValue,(sat_real P E T k.1).mpr ?_⟩⟩
  intro x o l
  exact (sat_both E l.1).mpr ((edgeValue x o l).trans
    ((answer x).trans (read f d u w i z j a da v k x o l)))

theorem valid_clock (h : Clock R b p)
    (data : let m := moved R true R.zero b
            Spine R m → ClockData T H F g m) : Valid D (Pool.domain F) g p := by
  obtain ⟨_,c,j,rfl,_⟩ := h
  rw [ax_eq] at c j ⊢
  have sp := spine _ c j
  erw [sp.equation]
  intro y m
  apply (sat_imp E m).mpr
  intro w
  obtain ⟨parts,read⟩ := data sp y m w
  exact (sat_imp E m).mpr (solve P E T H m read parts)

/-- 同一行原矩阵码上的三项读值。固定六式可与直接六叶共用。 -/
theorem modes {u : M.N} (ht : W.has t)
    (fixed : R5TranslateSorts.Six R (R.left u) → Valid D (Pool.domain F) g (R.left u))
    (sections : let b := R5TranslateRec.matrixCode R u
                ∀ k, CA R k b (R.left u) → CAData T F g k b)
    (pieces : let b := R5TranslateRec.matrixCode R u
              let m := moved R true R.zero b
              Clock R b (R.left u) → Spine R m → ∀ y, mem y (Pool.domain F) →
                Guard R g (dep R (ax R m)) (ax R m) y → Pieces T H F g m y)
    (matrix : let b := R5TranslateRec.matrixCode R u
              let m := moved R true R.zero b
              Clock R b (R.left u) → Spine R m → ∀ y, mem y (Pool.domain F) →
                Guard R g (dep R (ax R m)) (ax R m) y → ClockRead T H F g m y)
    (_other : R5TranslateSorts.Other R u) (m : Modes R u) : Valid D (Pool.domain F) g (R.left u) := by
  rcases m with h|h|h|h
  · exact fixed h
  · exact valid_ca P E T ht h (sections _ h)
  · exact valid_ca P E T ht h (sections _ h)
  exact valid_clock P E T H h fun sp y n d => ⟨pieces h sp y n d,matrix h sp y n d⟩

end R5NewClock.Proof.Low
