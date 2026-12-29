import OrdinalBridge.Refresh.Breaks

/-! The abstract rule that inserts lower labels and truncates a suffix has
a much smaller ceiling than the full physical path relation. This also
covers labels read as ranks of independent decorations below 02. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair.Refresh.Word
open OmegaY YNext.TreeBook Incoming Ordinal
open IBLP (Diagram B)
open IBLP.Shift (R)
open OrdinalBridge.FairSeed (two two_bounds)
open scoped Ordinal
noncomputable section
variable {α : Type} (f : α → Ordinal.{0}) {L M N : List α} {j d : α}

def weight : List α → Ordinal.{0}
  | [] => 0
  | i::L => ω ^ f i + weight L

theorem app (L M : List α) : weight f (L++M) = weight f L + weight f M := by
  induction L with
  | nil => simp [weight]
  | cons i L ih => rw [List.cons_append,weight,ih,weight,add_assoc]

theorem absorb (L M : List α) (h : f j < f d) :
    weight f (L++j::d::M) = weight f (L++d::M) := by
  have l := (isNormal_opow one_lt_omega0).strictMono h
  rw [app,app,weight,weight,←add_assoc (ω ^ f j),(isPrincipal_add_omega0_opow _).add_eq_right l]

theorem trim (M N : List α) (d : α) : weight f M < weight f (M++d::N) := by
  rw [app,weight]
  exact lt_add_of_pos_right _ ((opow_pos _ omega0_pos).trans_le le_self_add)

/-- Every finite insertion script used by the actual physical board. -/
theorem edits {L M : List ℕ} {n : ℕ} (e : LinkFair.Edits L M n) :
    weight (fun i : ℕ => (i : Ordinal.{0})) M = weight (fun i : ℕ => (i : Ordinal.{0})) L := by
  induction e with
  | nil => rfl
  | one h => exact absorb _ _ _ (Nat.cast_lt.mpr (Nat.lt_succ_of_le h))
  | join _ _ x y => exact y.trans x

theorem cut {L M N : List ℕ} {n d : ℕ} (e : LinkFair.Edits L (M++(d+1)::N) n) :
    weight (fun i : ℕ => (i : Ordinal.{0})) M < weight (fun i : ℕ => (i : Ordinal.{0})) L :=
  (trim _ _ _ _).trans_eq (edits e)

theorem bound {θ : Ordinal.{0}} (L : List α) (h : ∀ d ∈ L, f d < θ) : weight f L < ω ^ θ := by
  induction L with
  | nil => exact opow_pos _ omega0_pos
  | cons i L ih =>
    exact isPrincipal_add_omega0_opow _
      ((isNormal_opow one_lt_omega0).strictMono (h i (by simp)))
      (ih fun d m => h d (List.mem_cons_of_mem i m))

variable {K r : ℕ} {p : Play K r} {a : Point p} {q : Frame → ℕ}

/-- Arbitrary nondeterministic relabeling and history-dependent extra state
are allowed, provided a strict word-weight loss occurs at each exit. -/
def Supports (q : Frame → ℕ) (a : Point p) (L : List α) :=
  ∃ S : Point p → List α → Prop, S a L ∧ ∀ {t w}, S t w →
    ∀ {b}, Exit q b t → ∃ z, S b z ∧ weight f z < weight f w

theorem necessary (s : Supports f q a L) : depth q a ≤ weight f L := by
  obtain ⟨S,ini,step⟩ := s
  induction a using (exit_wf p q).induction generalizing L with
  | h a ih =>
    rw [depth,Acc.rank_eq,Ordinal.iSup_le_iff]
    intro b
    obtain ⟨z,t,h⟩ := step ini b.property
    exact Order.succ_le_iff.mpr ((ih _ b.property t).trans_lt h)

theorem below_two (L : List α) (h : ∀ d ∈ L, f d ≤ R B) : weight f L < two 1 := by
  have e := (two_bounds 1).2.2.1
  exact (bound f L (fun i m => (h i m).trans_lt B_two)).trans_eq e

theorem no_decorations (r : ℕ) (q : Frame → ℕ) (L : List Diagram) (h : ∀ d ∈ L, R d ≤ R B) :
    ¬ Supports R q (Incoming.zero 1 r) L := by
  intro s
  have w := (necessary R s).trans_lt (below_two R L h)
  rw [zero_depth] at w
  have u (i : ℕ) : two 1 < PTO.Fair.gamma 2 i := by
    induction i with
    | zero => exact (two_bounds 1).2.1
    | succ i ih => exact ih.trans ((typein_lt_type _ 0).trans (PTO.Fair.gamma_gap 2 i))
  exact w.not_ge (u r).le

/-- In particular no repeated use of `Source.cut` with the surviving word
as the next input suffices, even with unbounded script sizes. -/
theorem no_cuts (q : Frame → ℕ) (r : ℕ) (S : Point (bandGame 1 r) → List ℕ → Prop)
    (next : ∀ {t w}, S t w → ∀ {b}, Exit q b t →
      ∃ z d N n, S b z ∧ LinkFair.Edits w (z++(d+1)::N) n) (L : List ℕ) :
    ¬ S (Incoming.zero 1 r) L := by
  intro init
  let g := fun i : ℕ => (i : Ordinal.{0})
  have u : Supports g q (Incoming.zero 1 r) L := by
    refine ⟨S,init,?_⟩
    intro t w x b e
    obtain ⟨z,d,N,n,s,h⟩ := next x e
    exact ⟨z,s,cut h⟩
  have v := (necessary g u).trans_lt (bound g L (fun i _ => natCast_lt_omega0 i))
  rw [zero_depth] at v
  have eq := PTO.Fair.gamma_fixed 1 r
  exact v.not_ge ((opow_le_opow_right omega0_pos (fixed_large eq)).trans_eq eq)

#print axioms absorb
#print axioms edits
#print axioms cut
#print axioms necessary
#print axioms no_decorations
#print axioms no_cuts
end
end WeakRelay.LinkFair.Refresh.Word
