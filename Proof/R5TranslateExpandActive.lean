import R5TranslateExpandHead
import R5TranslateRowsCodes

/-! 限定为真正激活的分配式，由原判据 live 核准。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateExpand
open OneY.PairPTO.ACA R5UpperChecker R5UpperTranslation R5TranslateVerified
open R5TranslateRows (trial pr_live live_iff)
open Raw (PR PRPred)
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)

def candidate (t : ℕ) (u : α) :=
  let x := R.left (R.right u)
  let w := R.right (R.right (R.right u))
  imp R (gen R t x (imp R (R.left w) (R.right w))) (R.left u)

def active (t : ℕ) (h i : α) := R5TranslateRows.live R h i (num R 1) (candidate R t (slot R h i)) →
  audit R t (slot R h i)

def Selected (h : α) := ∀ i, i < R.S (top R h) → active R 5 h i ∧ active R 6 h i

theorem pr_selected : PRPred Selected := by
  have u := pr_slot PR.id.left PR.id.right
  have x := u.right.left
  have w := u.right.right.right
  have q := pr_imp w.left w.right
  have s (t : ℕ) := pr_imp (pr_neg (pr_ex t x (pr_neg q))) u.left
  have a (t : ℕ) := (pr_live PR.id.left PR.id.right (pr_num 1) (s t)).imp (pr_syntax x (s t))
  refine (((a 5).and (a 6)).allBound countProg.pr.succ).of_iff ?_
  intro N l z T r h
  simp only [Selected,active,candidate,audit,top,gen,r.left_pair,r.right_pair]

def selected : Extra checker where
  check := Selected
  pr := pr_selected
  valid h _ i m := ⟨fun _ => (audit_std h i m).1,fun _ => (audit_std h i m).2⟩

/-- 只涉及消去位置的行变量，不再检查另一种量词或非消去行。 -/
theorem selected_iff (h : α) : Selected R h ↔ ∀ i q g, i < R.S (top R h) → Elim R h i q g →
    Syntax R (R.left (R.right (slot R h i))) (imp R g (stmt R h i)) := by
  constructor
  · intro v i q g m e
    have a := (live_iff R (a:=num R 1) (p:=imp R g (stmt R h i)) (h:=h) (i:=i)).mpr
      ⟨1,rfl,m,.inr ⟨q,g,e,.inr ⟨rfl,rfl⟩⟩⟩
    rcases e with ⟨_,rfl,⟨_,rfl,_⟩|⟨_,rfl,_⟩⟩
    · exact (v i m).1 a
    exact (v i m).2 a
  intro v i m
  have active_one (t : ℕ) : active R t h i := by
    intro a
    obtain ⟨b,e,_,o⟩ := (live_iff R).mp a
    have eq : b = 1 := (R5TranslateRows.num_lt R).injective e.symm
    subst b
    rcases o with ⟨bad,_⟩|⟨q,g,u,⟨bad,_⟩|⟨_,p⟩⟩
    · contradiction
    · contradiction
    change Syntax R _ (candidate R t (slot R h i))
    rw [p]
    exact v i q g m u
  exact ⟨active_one 5,active_one 6⟩

theorem needed_selected {h : α} (v : Selected R h) : Needed R h :=
  fun i q g m e => ⟨_,(selected_iff R h).mp v i q g m e⟩

end
end R5TranslateExpand
