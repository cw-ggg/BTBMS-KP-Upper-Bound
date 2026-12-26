import R4ValidityCofinal

/-! Original ordinary forests. No formal top and no global well-order instance. -/
set_option autoImplicit false
namespace R5AdmissibleDomain
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw

abbrev Closed (m : ℕ) := {x : Forest // IsStd x ∧ x ≤ seed m}
abbrev LocalWO (m : ℕ) := IsWellOrder (Closed m) (· < ·)
abbrev GlobalWO := IsWellOrder BTBMS.Std BTBMS.Std.lt

def tip (m : ℕ) : Closed m := ⟨seed m, .seed m, le_rfl⟩

def inclusion (m : ℕ) : InitialSeg (α := Closed m) (· < ·) BTBMS.Std.lt where
  toFun a := ⟨a.val, a.property.1⟩
  inj' _ _ h := Subtype.ext (congrArg (fun b : BTBMS.Std => b.val) h)
  map_rel_iff' := Iff.rfl
  mem_range_of_rel' a b h :=
    ⟨⟨b.val, b.property, le_trans (show b.val < a.val from h).le a.property.2⟩, rfl⟩

theorem range_iff (m : ℕ) (x : BTBMS.Std) :
    (∃ y, inclusion m y = x) ↔ x.val ≤ seed m := by
  constructor
  · rintro ⟨y,rfl⟩; exact y.property.2
  · exact fun h => ⟨⟨x.val, x.property, h⟩,rfl⟩

private theorem branch_lt (i n : ℕ) :
    Tree.cmpCol compare (branch i n) (branch i (n+1)) = .lt := by
  induction n generalizing i with
  | zero => simp [branch, Tree.cmpCol, Tree.cmp, Tree.empty, Tree.cmpCols, Ordering.then]
  | succ n ih =>
    rw [branch.eq_2 i n, branch.eq_2 i (n+1)]
    simp [Tree.cmpCol, Tree.cmp, Tree.cmpCols, ih, Ordering.then]

theorem seed_strict : StrictMono seed := by
  apply strictMono_nat_of_lt_succ
  intro m
  cases m with
  | zero => decide +kernel
  | succ m =>
    change Tree.cmp compare (seed (m+1)) (seed (m+1+1)) = .lt
    simp [seed, Tree.cmp, Tree.cmpCols, branch_lt, Tree.cmpCol, Ordering.then]

/-- The archive permits the self-loop at the empty forest. -/
theorem cover {x : Forest} (hx : IsStd x) : ∃ m, x ≤ seed m := by
  induction hx with
  | seed m => exact ⟨m, le_rfl⟩
  | @expand x y n hx step ih =>
    by_cases h : x = Tree.empty
    · subst x; rw [expand_empty] at step; cases step; exact ih
    obtain ⟨m,b⟩ := ih
    exact ⟨m, le_trans (expand_lt h (std_inL hx).1 (std_inL hx).2.1 step).le b⟩

theorem exhaust (x : BTBMS.Std) : ∃ m y, inclusion m y = x := by
  obtain ⟨m,h⟩ := cover x.property
  exact ⟨m,(range_iff m x).mpr h⟩

theorem cofinal (x : BTBMS.Std) : ∃ m, x.val < seed m := by
  obtain ⟨m,h⟩ := cover x.property
  exact ⟨m+1,lt_of_le_of_lt h (seed_strict (Nat.lt_succ_self m))⟩

theorem accessible {m : ℕ} (w : LocalWO m) (a : Closed m) :
    Acc BTBMS.Std.lt (inclusion m a) := by
  apply Acc.of_fibration (inclusion m) _ (w.wf.apply a)
  intro x y h
  obtain ⟨z,rfl⟩ := (inclusion m).mem_range_of_rel h
  exact ⟨z, (inclusion m).map_rel_iff.mp h, rfl⟩

theorem globalWO (w : ∀ m, LocalWO m) : GlobalWO where
  trichotomous x y h g := Subtype.ext (le_antisymm (not_lt.mp g) (not_lt.mp h))
  wf := by
    constructor
    intro x
    obtain ⟨m,a,rfl⟩ := exhaust x
    exact accessible (w m) a

theorem global_iff : GlobalWO ↔ ∀ m, LocalWO m := by
  refine ⟨fun w m => ?_, globalWO⟩
  letI := w
  exact (inclusion m).toRelEmbedding.isWellOrder

/-- Lemma 1.2 for each actual seed. Cofinality across seeds is supplied by
`R4Validity.accessible_of_stop`, not by the local termination hypothesis. -/
theorem local_iff_stop (m : ℕ) : LocalWO m ↔ Acc Raw.Step (limitChild m) := by
  rw [← enc_seed]
  constructor
  · intro w
    apply Acc.of_fibration (fun a : Closed m => enc a.val) _ (w.wf.apply (tip m))
    intro a y h
    obtain ⟨f,hf,rfl⟩ := path_of_std a.property.1 (.single h)
    obtain ⟨ne,n,step⟩ := h
    have lt := (lt_iff _ _).mp (fs_lt (generated_of_std a.property.1) ne step)
    exact ⟨⟨f,hf,le_trans lt.le a.property.2⟩,lt,rfl⟩
  · intro h
    have a := accessible_of_stop (inclusion m (tip m)) h
    refine {trichotomous := fun _ _ u v => le_antisymm (not_lt.mp v) (not_lt.mp u), wf := ⟨?_⟩}
    intro x
    have b : Acc BTBMS.Std.lt (inclusion m x) := by
      rcases x.property.2.lt_or_eq with l|e
      · exact a.inv l
      · exact (show x = tip m from Subtype.ext e).symm ▸ a
    exact Subrelation.accessible (fun {_ _} e => (inclusion m).map_rel_iff.mpr e)
      (InvImage.accessible (inclusion m) b)

theorem local_iff_no_descent (m : ℕ) : LocalWO m ↔
    ¬ ∃ f : ℕ → Expr, f 0 = limitChild m ∧ ∀ n, Raw.Step (f (n+1)) (f n) := by
  rw [local_iff_stop, ← not_acc_iff_exists_descending_chain, not_not]

/-- The paper's genuine step, oriented as a predecessor relation. -/
def genuine (y x : Forest) := x ≠ Tree.empty ∧ ∃ n, BTBMS.expand x n = some y

theorem raw_of_genuine_stop {x : Forest} (h : Acc genuine x) (s : IsStd x) :
    Acc Raw.Step (enc x) := by
  induction h with
  | intro x _ ih =>
    constructor
    rintro y ⟨ne,n,e⟩
    rw [fs_eq (std_inL s)] at e
    obtain ⟨z,t,rfl⟩ := Option.map_eq_some_iff.mp e
    exact ih z ⟨fun a => ne (a ▸ enc_empty),n,t⟩ (.expand n s t)

theorem local_iff_genuine (m : ℕ) : LocalWO m ↔
    ¬ ∃ f : ℕ → Forest, f 0 = seed m ∧ ∀ n, genuine (f (n+1)) (f n) := by
  rw [← not_acc_iff_exists_descending_chain,not_not]
  constructor
  · intro w
    apply Acc.of_fibration (fun x : Closed m => x.val) _ (w.wf.apply (tip m))
    rintro x y ⟨ne,n,e⟩
    have v := std_inL x.property.1
    have l := expand_lt ne v.1 v.2.1 e
    exact ⟨⟨y,.expand n x.property.1 e,le_trans l.le x.property.2⟩,l,rfl⟩
  · intro h
    apply (local_iff_stop m).mpr
    rw [← enc_seed]
    exact raw_of_genuine_stop h (.seed m)

noncomputable def B (w : GlobalWO) := @Ordinal.type BTBMS.Std BTBMS.Std.lt w
noncomputable def segmentType (m : ℕ) (w : LocalWO m) := @Ordinal.type (Closed m) (· < ·) w

/-- The endpoint contributes one more than its strict initial-segment rank. -/
theorem closed_eq (w : GlobalWO) (m : ℕ) (v : LocalWO m) :
    segmentType m v = Order.succ (@Ordinal.typein _ BTBMS.Std.lt w (inclusion m (tip m))) := by
  letI := w
  letI := v
  rw [Ordinal.typein_apply]
  apply le_antisymm _ (Order.succ_le_of_lt (Ordinal.typein_lt_type _ _))
  apply le_of_forall_lt
  intro t ht
  obtain ⟨x,rfl⟩ := Ordinal.typein_surj (α := Closed m) (· < ·) ht
  exact Order.lt_succ_of_le (not_lt.mp fun h => not_lt_of_ge x.property.2
    ((Ordinal.typein_lt_typein (α := Closed m) (· < ·)).mp h))

theorem segment_strict (w : ∀ m, LocalWO m) : StrictMono (fun m => segmentType m (w m)) := by
  intro m n h
  letI := globalWO w
  change segmentType m (w m) < segmentType n (w n)
  rw [closed_eq (globalWO w) m, closed_eq (globalWO w) n]
  exact Order.succ_lt_succ ((Ordinal.typein_lt_typein BTBMS.Std.lt).mpr (seed_strict h))

theorem type_eq (w : ∀ m, LocalWO m) : B (globalWO w) = ⨆ m, segmentType m (w m) := by
  letI := globalWO w
  apply le_antisymm
  · apply le_of_forall_lt
    intro t ht
    obtain ⟨x,rfl⟩ := Ordinal.typein_surj BTBMS.Std.lt ht
    obtain ⟨m,a,rfl⟩ := exhaust x
    letI := w m
    rw [Ordinal.typein_apply]
    exact lt_of_lt_of_le (Ordinal.typein_lt_type _ a)
      (Ordinal.le_iSup (fun i => segmentType i (w i)) m)
  · apply Ordinal.iSup_le
    intro m
    letI := w m
    exact (inclusion m).ordinal_type_le

end R5AdmissibleDomain
