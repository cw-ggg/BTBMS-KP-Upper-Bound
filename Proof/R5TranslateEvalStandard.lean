import R5TranslateEvalRules
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateEval
open OneY.PairPTO OneY.PairPTO.ACA R5UpperTranslation R5UpperKB.Machine
open R5TranslateVerified (twice twice_zero twice_succ pr_twice plainProg Plain)
open Raw (PR PRPred Func Pred)
open Nat.Partrec (Code)
open scoped Classical
noncomputable section
local notation "M" => RawModel.standardModel
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
open R5TranslateLeaves (T B)
open R5TranslateVerified.T (succ_std pair_std)

theorem J_std (a b : Code) : J M (indexOf a) (indexOf b) = indexOf (.pair a b) := by
  simp only [J,block,succ_std,pair_std,R5TranslateVerified.twice_std,indexOf,
    Code.encodeCode_eq,Code.encodeCode.eq_5]; omega

theorem I_std (a b : Code) : I M (indexOf a) (indexOf b) = indexOf (.prec a b) := by
  simp only [I,J,block,succ_std,pair_std,R5TranslateVerified.twice_std,indexOf,
    Code.encodeCode_eq,Code.encodeCode.eq_7]; omega

theorem C_std (a b : Code) : C M (indexOf a) (indexOf b) = indexOf (.comp a b) := by
  simp only [C,I,J,block,succ_std,pair_std,R5TranslateVerified.twice_std,indexOf,
    Code.encodeCode_eq,Code.encodeCode.eq_6]; omega

theorem S_std (a : Code) : S M (indexOf a) = indexOf (.rfind' a) := by
  simp only [S,block,succ_std,R5TranslateVerified.twice_std,indexOf,
    Code.encodeCode_eq,Code.encodeCode.eq_8]; omega

theorem evaln (t f : ℕ) (h : f ≤ t) (k : Code) (x y : ℕ) :
    Done M t (indexOf k) f x y ↔ Code.evaln f k x = some y := by
  induction f generalizing k x y with
  | zero => rw [Code.evaln]; exact iff_of_false (empty M _ _ _ _) (by simp)
  | succ f ih =>
    have prevF := ih (Nat.le_of_succ_le h)
    have m : (M).S f ≤ t := h
    have B (z : ℕ) : z < (M).S f ↔ z ≤ f := Nat.lt_succ_iff
    change Done M t (indexOf k) ((M).S f) x y ↔ _
    induction k generalizing x y with
    | zero =>
      rw [show indexOf .zero = num M 0 from rfl,atom0 M m,B,Code.evaln]
      by_cases l : x ≤ f <;> simp [l,eq_comm]; rfl
    | succ =>
      rw [show indexOf .succ = num M 1 from rfl,atom1 M m,B,Code.evaln]
      by_cases l : x ≤ f <;> simp [l,eq_comm]; rfl
    | left =>
      rw [show indexOf .left = num M 2 from rfl,atom2 M m,B,Code.evaln]
      by_cases l : x ≤ f <;> simp [l,eq_comm]; rfl
    | right =>
      rw [show indexOf .right = num M 3 from rfl,atom3 M m,B,Code.evaln]
      by_cases l : x ≤ f <;> simp [l,eq_comm]; rfl
    | pair a b ha hb =>
      rw [← J_std,pair M m,B,Code.evaln]
      simp only [ha,hb,pair_std]
      by_cases l : x ≤ f
      · cases Code.evaln (f+1) a x <;> cases Code.evaln (f+1) b x <;> simp [l,eq_comm,Seq.seq]
      simp [l]
    | comp a b ha hb =>
      rw [← C_std,compose M m,B,Code.evaln]
      simp only [ha,hb]
      by_cases l : x ≤ f
      · cases Code.evaln (f+1) b x <;> simp [l]
      simp [l]
    | prec a b ha hb =>
      obtain ⟨z,i,rfl⟩ : ∃ z i, (M).pair z i = x := ⟨_,_,Nat.pair_unpair _⟩
      rw [← I_std,Code.evaln]
      cases i with
      | zero =>
        change Done M _ _ _ ((M).pair z (M).zero) _ ↔ _
        rw [start M m,B,ha]
        by_cases l : Nat.pair z 0 ≤ f <;> simp [pair_std,Nat.unpaired,l,show (M).zero=0 from rfl]
      | succ i =>
        change Done M _ _ _ ((M).pair z ((M).S i)) _ ↔ _
        rw [step M m,B,I_std]
        rw [succ_std] at hb
        simp only [hb,prevF,pair_std,succ_std]
        by_cases l : Nat.pair z (i+1) ≤ f
        · cases e : Code.evaln f (.prec a b) (Nat.pair z i) <;> simp [l,Nat.unpaired,e]
        simp [l]
    | rfind' a ha =>
      obtain ⟨z,i,rfl⟩ : ∃ z i, (M).pair z i = x := ⟨_,_,Nat.pair_unpair _⟩
      rw [← S_std,find M m,B,S_std,Code.evaln]
      rw [succ_std] at ha
      simp only [ha,prevF,pair_std,succ_std,show (M).zero=0 from rfl]
      by_cases l : Nat.pair z i ≤ f
      · cases e : Code.evaln (f+1) a (Nat.pair z i) with
        | none => simp [l,Nat.unpaired,e]
        | some v => by_cases q : v=0 <;> simp [l,Nat.unpaired,e,q,eq_comm]
      simp [l]

def run (k x y : α) := ∃ t, Done R t k t x y

def check (z : α) := Done R (R.right z) (R.left (R.left z)) (R.right z)
  (R.right (R.left z)) R.one

theorem pr_check : PRPred check :=
  (pr_value PR.id.right PR.id.left.left PR.id.right PR.id.left.right).eq
    (PR.zero.succ.pair PR.zero.succ)

theorem std (z : ℕ) : check M z ↔ bounded z := by
  let e := z.unpair.1.unpair.1
  have a := evaln z.unpair.2 z.unpair.2 le_rfl (R5TranslateLeaves.text e) z.unpair.1.unpair.2 1
  rw [R5TranslateLeaves.index_text] at a
  unfold bounded R5AdmissibleRoot.yes
  rw [Nat.pair_unpair]; exact a

theorem checked : ∃ a : Test bounded, ∀ {β : Type} [LinearOrder β] [Zero β]
    {V : ℕ → β → β → Prop} (r : RawModel V) (e x y t : β),
    R5TranslateSymbols.Hit r a e x y t ↔ Done r t e t (r.pair x y) r.one := by
  obtain ⟨c,h,u⟩ := pr_check
  have v {β : Type} [LinearOrder β] [Zero β] {V : ℕ → β → β → Prop}
      (r : RawModel V) (z : β) : r.run (Raw.bit c) z r.one ↔ check r z :=
    (r.bit_iff c h z).trans (u r z)
  refine ⟨⟨_,Raw.bit_noSearch h,?_⟩,?_⟩
  · intro z
    have b := (v M z).trans (std z)
    apply Part.eq_some_iff.mpr
    split
    · next l => exact b.mpr l
    · next l => exact ((M).bit_output c h z).resolve_right (mt b.mp l)
  intro β _ _ V r e x y t
  change V (indexOf (Raw.bit c)) (r.pair e (r.pair x y)) t ↔ _
  refine (r.test _ _ _).trans ((v r _).trans ?_)
  simp only [check,r.left_pair,r.right_pair]

def P : Parts R5UpperChecker.checker := {R5TranslateSymbols.P with fuel := checked.choose}

theorem yes (e x y t : α) : Yes R P e x y t ↔ Done R t e t (R.pair x y) R.one :=
  checked.choose_spec R _ _ _ _

theorem standard_fuel (e x y t : ℕ) : Yes M P e x y t ↔ Yes M R5TranslateSymbols.P e x y t :=
  (yes_std P _ _ _ _).trans (yes_std R5TranslateSymbols.P _ _ _ _).symm
end
end R5TranslateEval
