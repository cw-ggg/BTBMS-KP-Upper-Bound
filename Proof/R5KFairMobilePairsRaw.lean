import R5KFairMobileTree
set_option autoImplicit false
noncomputable section
namespace R5KFairMobilePairs
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
inductive Raw where
  | leaf (a : ℕ ⊕ Point)
  | add (x y : Raw)
inductive Shape where
  | leaf (a : Option ℕ)
  | add (x y : Shape)
  deriving Countable
namespace Raw
abbrev Head := ℕ ⊕ Point
abbrev pure (n : ℕ) := leaf (.inl n)
abbrev cap (p : Point) := leaf (.inr p)
noncomputable def shape : Raw → Shape
  | .leaf a => .leaf (a.elim some (fun _ => none))
  | .add x y => .add x.shape y.shape
noncomputable def pts : Raw → List Point
  | .leaf a => a.elim (fun _ => []) (fun p => [p])
  | .add x y => x.pts ++ y.pts
noncomputable def head : Raw → Head
  | .leaf a => a
  | .add _ y => y.head
noncomputable def kids : Raw → List Raw
  | .leaf _ => []
  | .add x y => x :: y.kids
def pack (a : Head) (l : List Raw) := l.foldr add (leaf a)
@[simp] theorem head_pack (a : Head) (l : List Raw) : (pack a l).head = a := by
  induction l <;> simp_all [pack,head]
@[simp] theorem kids_pack (a : Head) (l : List Raw) : (pack a l).kids = l := by
  induction l <;> simp_all [pack,kids]
@[simp] theorem pack_self (x : Raw) : pack x.head x.kids = x := by
  induction x <;> simp_all [pack,kids,head]
theorem pts_pack (a : Head) (l : List Raw) : (pack a l).pts = l.flatMap pts ++ (leaf a).pts := by
  induction l <;> simp_all [pack,pts]
variable {x y z : Raw} {p q : Point} {a : Head} {l : List Raw}
theorem len (e : x.shape = y.shape) : x.pts.length = y.pts.length := by
  induction x generalizing y with
  | leaf i => cases i <;> rcases y with (_|_)|_ <;> simp_all [shape,pts]
  | add x z i j =>
    cases y with
    | leaf => simp [shape] at e
    | add u v => simp only [shape,Shape.add.injEq] at e; simp [pts,i e.1,j e.2]
theorem inj (e : x.shape = y.shape) (d : x.pts = y.pts) : x = y := by
  induction x generalizing y with
  | leaf i => cases i <;> rcases y with (_|_)|_ <;> simp_all [shape,pts]
  | add u v i j =>
    cases y with
    | leaf => simp [shape] at e
    | add a b =>
      simp only [shape,Shape.add.injEq] at e
      obtain ⟨h,k⟩ := List.append_inj d (len e.1)
      rw [i e.1 h,j e.2 k]
def serial : Shape ↪ ℕ := ⟨_,(Countable.exists_injective_nat Shape).choose_spec⟩
def key (x : Raw) := toLex (serial x.shape,x.pts)
instance : LinearOrder Raw := LinearOrder.lift' key (by
  intro x y h
  exact inj (serial.injective (congrArg (fun t => (ofLex t).1) h)) (congrArg (fun t => (ofLex t).2) h))
def prior (x : Raw) (p : Point) := ∀ q ∈ x.pts, q < p
def within (a : Head) (x : Raw) := match a with
  | .inl n => ∃ i, x = pure i ∧ Mem R5KFairOrdinal.V i n
  | .inr p => x.prior p
def extra (a : Head) (x : Raw) := x.pts ≠ [] ∧ ¬within a x
def rel (x y : Raw) := within y.head x ∨ x ∈ y.kids
inductive Valid : Raw → Prop where
  | build (a : Head) (l : List Raw) (ord : l.Pairwise (· < ·))
      (d : ∀ x ∈ l, Valid x) (e : ∀ x ∈ l, extra a x) : Valid (pack a l)
theorem leaf_ok (a : Head) : Valid (leaf a) := Valid.build a [] (by simp) (by simp) (by simp)
theorem Valid.ord (h : Valid x) : x.kids.Pairwise (· < ·) := by
  cases h with | build a l r => rw [kids_pack]; exact r
theorem Valid.data (h : Valid x) : ∀ t ∈ x.kids, Valid t ∧ extra x.head t := by
  cases h with | build a l _ d e => rw [kids_pack,head_pack]; exact fun _ m => ⟨d _ m,e _ m⟩
theorem kid_sub (h : y ∈ x.kids) : y.pts ⊆ x.pts := by
  intro p m; rw [← pack_self x,pts_pack]; exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_,h,m⟩)
theorem head_sub (x : Raw) : (leaf x.head).pts ⊆ x.pts := by
  conv_rhs => rw [← pack_self x,pts_pack]
  exact List.subset_append_right ..
theorem pure_iff (v : Valid x) : x.pts = [] ↔ ∃ n, x = pure n := by
  refine ⟨fun e => ?_,by rintro ⟨n,rfl⟩; rfl⟩
  have j : x.kids = [] := List.eq_nil_iff_forall_not_mem.mpr fun t h =>
    (v.data _ h).2.1 (List.subset_nil.mp (e ▸ kid_sub h))
  have b := head_sub x
  rw [e] at b
  rw [← pack_self x,j]; cases h : x.head with
  | inl n => exact ⟨n,rfl⟩
  | inr p => rw [h] at b; exact (List.not_mem_nil (b List.mem_cons_self)).elim
theorem prior_pure (i : ℕ) (p : Point) : prior (pure i) p := by intro _ h; cases h
@[simp] theorem rel_pure (x : Raw) (i : ℕ) : rel x (pure i) ↔ ∃ j, x = pure j ∧ Mem R5KFairOrdinal.V j i :=
  or_iff_left (List.not_mem_nil)
@[simp] theorem rel_cap (x : Raw) (p : Point) : rel x (cap p) ↔ prior x p := or_iff_left List.not_mem_nil
theorem rel_low (m : rel x y) (h : prior y p) : prior x p := by
  rcases m with m|m
  · have k := head_sub y
    cases e : y.head with
    | inl n => rw [e] at m; obtain ⟨i,rfl,_⟩ := m; exact prior_pure i p
    | inr q =>
      rw [e] at m k
      exact fun _ r => (show prior x q from m) _ r |>.trans (h _ (k List.mem_cons_self))
  exact fun _ r => h _ (kid_sub m r)
end Raw
end R5KFairMobilePairs
