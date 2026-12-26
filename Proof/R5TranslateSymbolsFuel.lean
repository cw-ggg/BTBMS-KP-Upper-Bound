import R5TranslateSymbolsClock
import R5TranslateEndBuild

/-! 给固定的无搜索关系号加一次复核。保留原受检头及其余内部号的逐燃料测试。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5TranslateSymbols
open OneY.PairPTO OneY.PairPTO.ACA Calibration R5UpperTranslation R5UpperKB.Machine
open Raw (PR PRPred)
open Nat.Partrec (Code)
open scoped Classical
noncomputable section
local notation "M" => RawModel.standardModel
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
    (A : Test bounded) {c : Code} (hc : NoSearch c)

def clock : Prog (fun n => ((timed c hc).choose n).2) :=
  build (Primrec.snd.comp (timed c hc).choose_spec.1)

theorem sufficient (x y : ℕ) (s : standard (indexOf c) x y) :
    R5AdmissibleRoot.yes (indexOf c) x y ((clock hc).val M (Nat.pair x y)) := by
  have h := (timed c hc).choose_spec.2 (Nat.pair x y)
  have e := Part.mem_unique (Code.evaln_sound h) ((Raw.standard_test_code _ _ _).mp s)
  rw [R5AdmissibleRoot.yes,Prog.std]
  simp only [indexOf, Denumerable.ofNat_encode]
  exact h.trans (congrArg some e)

def Hit (e x y t : α) := W (indexOf A.code) (R.pair e (R.pair x y)) t

def review (hc : NoSearch c) (e x y t : α) :=
  (e = num R (indexOf c) ∧ W (indexOf c) x y ∧
    (Hit R A e x y t ∨ t = (clock hc).val R (R.pair x y))) ∨
  (e ≠ num R (indexOf c) ∧ Hit R A e x y t)

def decoded (hc : NoSearch c) (z : α) := review R A hc (R.left (R.left z))
  (R.left (R.right (R.left z))) (R.right (R.right (R.left z))) (R.right z)

theorem pr_decoded : PRPred (fun r => decoded r A hc) := by
  have e := PR.id.left.left
  have x := PR.id.left.right.left
  have y := PR.id.left.right.right
  have i := e.eq (pr_num (indexOf c))
  have s := (e.pair (x.pair y)).rel PR.id.right A.ns
  exact (i.and ((x.rel y hc).and (s.or (PR.id.right.eq ((clock hc).pr.comp (x.pair y)))))).or
    (i.neg.and s)

theorem hit_std (e x y t : ℕ) : Hit M A e x y t ↔ R5AdmissibleRoot.yes e x y t := by
  change standard (indexOf A.code) (Nat.pair e (Nat.pair x y)) t ↔ _
  simp only [std_test,bounded,Nat.unpair_pair]

theorem review_std (e x y t : ℕ) : review M A hc e x y t ↔ R5AdmissibleRoot.yes e x y t := by
  rw [review,hit_std,num_std]
  by_cases a : e = indexOf c
  · subst e
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
    exact ⟨fun m => m.2.elim id (fun p => p.symm ▸ sufficient hc x y m.1),fun r => ⟨⟨t,r⟩,.inl r⟩⟩
  simp [a]

theorem checked : ∃ v : Test bounded, ∀ {β : Type} [LinearOrder β] [Zero β]
    {T : ℕ → β → β → Prop} (r : RawModel T) (e x y t : β),
    Hit r v e x y t ↔ review r A hc e x y t := by
  obtain ⟨a,p,u⟩ := pr_decoded A hc
  have v {β : Type} [LinearOrder β] [Zero β] {T : ℕ → β → β → Prop}
      (r : RawModel T) (z : β) : r.run (Raw.bit a) z r.one ↔ decoded r A hc z :=
    (r.bit_iff a p z).trans (u r z)
  refine ⟨⟨_,Raw.bit_noSearch p,?_⟩,?_⟩
  · intro z
    have b : (M).run (Raw.bit a) z (M).one ↔ bounded z :=
      (v M z).trans (review_std A hc _ _ _ _)
    apply Part.eq_some_iff.mpr
    split
    · next h => exact b.mpr h
    · next h => exact ((M).bit_output a p z).resolve_right (mt b.mp h)
  intro β _ _ T r e x y t
  change T (indexOf (Raw.bit a)) (r.pair e (r.pair x y)) t ↔ _
  refine (r.test _ _ _).trans ((v r _).trans ?_)
  simp only [decoded,r.left_pair,r.right_pair]

def patch (hc : NoSearch c) := (checked A hc).choose

theorem kept {e : α} (a : e ≠ num R (indexOf c)) (x y t : α) :
    Hit R (patch A hc) e x y t ↔ Hit R A e x y t := by
  rw [patch,(checked A hc).choose_spec R,review]; simp [a]

theorem correct (x y : α) : (∃t, Hit R (patch A hc) (num R (indexOf c)) x y t) ↔
    W (indexOf c) x y := by
  refine (exists_congr (fun t => (checked A hc).choose_spec R _ x y t)).trans ?_
  simp only [review,true_and,ne_eq,not_true_eq_false,false_and,or_false]
  exact ⟨fun ⟨_,p,_⟩ => p,fun p => ⟨_,p,.inr rfl⟩⟩

end
end R5TranslateSymbols
