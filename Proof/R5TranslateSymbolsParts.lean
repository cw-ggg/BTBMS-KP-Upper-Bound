import R5TranslateSymbolsFuel

/-! B 的头、节点、长度、读字程序不变。三次校正均作用于同一个 bounded 测试。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5TranslateSymbols
open OneY.PairPTO OneY.PairPTO.ACA Calibration R5UpperTranslation R5UpperKB R5UpperKB.Machine
open R5UpperChecker (checker)
open Nat.Partrec (Code)
open scoped Classical
noncomputable section
local notation "M" => RawModel.standardModel
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)

theorem leftNS : NoSearch (Raw.runCode .left) := by repeat' constructor
theorem rightNS : NoSearch (Raw.runCode .right) := by repeat' constructor
theorem succNS : NoSearch (Raw.runCode .succ) := by repeat' constructor

def P : Parts checker := {R5TranslateEnd.B with fuel := patch (patch (patch D.fuel leftNS) rightNS) succNS}

def Reserved (k : ℕ) := k=Raw.fstIndex ∨ k=Raw.sndIndex ∨ k=Raw.succIndex

theorem outside {e : α} (a : ∀ k, Reserved k → e ≠ num R k) (x y t : α) :
    Yes R P e x y t ↔ Yes R D e x y t :=
  (kept R _ succNS (a _ (.inr (.inr rfl))) x y t).trans
    ((kept R _ rightNS (a _ (.inr (.inl rfl))) x y t).trans
      (kept R D.fuel leftNS (a _ (.inl rfl)) x y t))

theorem every_fuel (e x y t : ℕ) : Yes M P e x y t ↔ Yes M D e x y t :=
  (yes_std P _ _ _ _).trans (yes_std D _ _ _ _).symm

theorem still {a : Test bounded} {c : Code} (hc : NoSearch c) {i : ℕ} {x y : α}
    (v : (∃t, Hit R a (num R i) x y t) ↔ W i x y) :
    (∃t, Hit R (patch a hc) (num R i) x y t) ↔ W i x y := by
  by_cases e : num R i = num R (indexOf c)
  · have h : StrictMono (num R) := strictMono_nat_of_lt_succ fun i => by
      rw [num,R.s]; exact R.M.lt_next _
    rw [h.injective e]; exact correct R a hc x y
  exact (exists_congr (kept R a hc e _ _)).trans v

theorem fixed_yes {k : ℕ} (k₀ : Reserved k) (x y : α) :
    (∃ t, Yes R P (num R k) x y t) ↔ W k x y := by
  rcases k₀ with rfl|rfl|rfl
  · exact still R succNS (still R rightNS (correct R D.fuel leftNS x y))
  · exact still R succNS (correct R (patch D.fuel leftNS) rightNS x y)
  exact correct R (patch (patch D.fuel leftNS) rightNS) succNS x y

theorem actual_index : W (indexOf (implementation P).index) = Cmp R P ∧
    (∀ x y, (implementation P).index.eval (Nat.pair x y) =
      Part.some (if R5AdmissibleRoot.earlier checker x y then 1 else 0)) ∧
    (∀ h, Pass R P h ↔ R5TranslateEnd.Strict R h) :=
  ⟨same P R,(implementation P).computes,R5TranslateEnd.pass_checked R⟩

end
end R5TranslateSymbols
