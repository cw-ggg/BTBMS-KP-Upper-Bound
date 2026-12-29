import R5KGraphCeilingBands

/-! 两个有序集间，候选先给定，有限放置可随抽样变化。 -/
set_option autoImplicit false
noncomputable section
namespace R5KGraphCeiling
open Ordinal OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin GapStudy.Separation R5KFullRoute
open scoped Classical
section
variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}

def Fits (r : X → X → Prop) (s : Y → Y → Prop) (M : X → Finset Y) (S : Finset X) (f : X → Y) :=
  (∀ x ∈ S, f x ∈ M x) ∧ ∀ x ∈ S, ∀ y ∈ S, r x y → s (f x) (f y)

def Check (r : X → X → Prop) (s : Y → Y → Prop) :=
  ∃ M, ∀ S, ∃ f, Fits r s M S f

private theorem stable {x : X} {M : X → Finset Y} (T : X → Y → Prop)
    (ok : ∀ S, ∃ f, Fits r s M S f ∧ T x (f x)) :
    ∃ y, T x y ∧ ∀ S, ∃ f, Fits r s M S f ∧ f x = y := by
  by_contra h
  have bad (y) : ∃ S, T x y → ∀ f, Fits r s M S f → f x ≠ y := by
    by_contra! d
    exact h ⟨y,(d ∅).1,fun S => (d S).2⟩
  choose S refuse using bad
  obtain ⟨f,⟨mem,inc⟩,b⟩ := ok (insert x ((M x).biUnion S))
  have sub : S (f x) ⊆ insert x ((M x).biUnion S) := fun y l =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨_,mem _ (Finset.mem_insert_self ..),l⟩)
  exact refuse _ b f ⟨fun y l => mem _ (sub l),fun _ l _ k => inc _ (sub l) _ (sub k)⟩ rfl

theorem check_iff [IsWellOrder X r] [IsWellOrder Y s] : Check r s ↔ type r ≤ type s := by
  constructor
  · rintro ⟨M,h⟩
    let A (x : X) := {y | ∀ S, ∃ f, Fits r s M S f ∧ f x = y}
    have existsA (x : X) : (A x).Nonempty := by
      obtain ⟨y,_,t⟩ := stable (x:=x) (M:=M) (r:=r) (s:=s) (fun _ _ => True) (by
        intro S; obtain ⟨f,t⟩ := h S; exact ⟨f,t,trivial⟩)
      exact ⟨y,t⟩
    choose g a least using fun x => (inferInstance : IsWellOrder Y s).wf.has_min (A x) (existsA x)
    have mono (x y : X) (l : r x y) : s (g x) (g y) := by
      obtain ⟨z,u,v⟩ := stable (x:=x) (M:=M) (r:=r) (s:=s) (fun _ z => s z (g y)) (by
        intro S
        obtain ⟨f,⟨mem,inc⟩,e⟩ := a y (insert x (insert y S))
        have sub : S ⊆ insert x (insert y S) := fun _ t => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem t)
        refine ⟨f,⟨fun _ t => mem _ (sub t),fun _ t _ b => inc _ (sub t) _ (sub b)⟩,?_⟩
        rw [← e]; exact inc _ (by simp) _ (by simp) l)
      exact (typein_lt_typein s).mp (((typein_le_typein s).mpr (least x z v)).trans_lt
        ((typein_lt_typein s).mpr u))
    exact (RelEmbedding.ofMonotone g mono).ordinal_type_le
  intro h
  obtain ⟨e⟩ := type_le_iff'.mp h
  exact ⟨fun x => {e x},fun _ => ⟨e,fun _ _ => Finset.mem_singleton_self _,
    fun _ _ _ _ t => e.map_rel_iff.mpr t⟩⟩
end

abbrev Front {Q : Declared.Order} (i : Row Q) := Subrel (Prior Q) (fun x => Prior Q x i)
abbrev names := ((· < ·) : D → D → Prop)

def Sample (Q : Declared.Order) (i : Row Q) (keep : Row Q → Prop) :=
  Check names (Front i) ∧ Check (Front i) names ∧
  ∀ n : ℕ, ∃ f : Fin n → Row Q, (∀ x, Prior Q i (f x) ∧ keep (f x)) ∧
    ∀ x y, x < y → Prior Q (f x) (f y)

variable {Q : Declared.Order} {i j : Row Q}

abbrev Witness (Q : Declared.Order) (i j : Row Q) := Sample Q i (fun x => Prior Q x j)
abbrev Tail (Q : Declared.Order) (i : Row Q) := Sample Q i (fun _ => True)

theorem sample_iff (o : OrderD) {keep : Row Q → Prop} {b : Ordinal.{0}}
    (le : b ≤ Q.otp) (ok : ∀ x, keep x ↔ rank Q x < b) :
    Sample Q i keep ↔ rank Q i = mass o ∧ ceiling o ≤ b := by
  letI := o
  letI := Q.wo
  have cut : type (Front i) = rank Q i := type_subrel _ _
  rw [Sample,check_iff,check_iff,cut]
  constructor
  · rintro ⟨l,u,t⟩
    have eq : rank Q i = mass o := le_antisymm u l
    refine ⟨eq,le_of_not_gt ?_⟩
    intro h
    obtain ⟨x,a,b⟩ := (Ordinal.lt_add_iff omega0_pos.ne').mp h
    obtain ⟨n,rfl⟩ := lt_omega0.mp a
    obtain ⟨f,g,s⟩ := t (n+1)
    have inc (k : ℕ) (z : k < n+1) : mass o + k < rank Q (f ⟨k,z⟩) := by
      induction k with
      | zero => simpa only [Nat.cast_zero,add_zero,← eq] using
          (show rank Q i < rank Q (f ⟨0,z⟩) from (typein_lt_typein _).mpr (g _).1)
      | succ k ih =>
        rw [Nat.cast_succ,← add_assoc]
        exact (Order.succ_le_iff.mpr (ih (by omega))).trans_lt
          ((typein_lt_typein _).mpr (s _ _ (by exact Nat.lt_succ_self _)))
    exact b.not_gt ((inc n (by omega)).trans ((ok _).mp (g _).2))
  rintro ⟨e,h⟩
  refine ⟨e.ge,e.le,fun n => ?_⟩
  have b (x : Fin n) : mass o + (↑(x.val+1) : Ordinal.{0}) < b :=
    (add_lt_add_right (natCast_lt_omega0 (x.val+1)) _).trans_le h
  choose f a using fun x => typein_surj (Prior Q) ((b x).trans_le le)
  refine ⟨f,fun x => ⟨(typein_lt_typein _).mp ?_,(ok _).mpr ((a x).trans_lt (b x))⟩,
    fun x y l => (typein_lt_typein _).mp ?_⟩
  · exact e.trans_lt (((lt_add_iff_pos_right _).mpr (by positivity)).trans_eq (a x).symm)
  exact (a x).trans_lt ((add_lt_add_right (Nat.cast_lt.mpr (Nat.succ_lt_succ l)) _).trans_eq (a y).symm)

theorem witness_iff (o : OrderD) : Witness Q i j ↔ rank Q i = mass o ∧ ceiling o ≤ rank Q j := by
  letI := Q.wo
  exact sample_iff o (typein_lt_type (Prior Q) j).le (fun _ => (typein_lt_typein _).symm)

theorem tail_iff (o : OrderD) : Tail Q i ↔ rank Q i = mass o ∧ ceiling o ≤ Q.otp := by
  letI := Q.wo
  exact sample_iff o le_rfl (fun _ => iff_of_true trivial (typein_lt_type (Prior Q) _))

def Tested := ∃ (Q : Declared.Order) (i j : Row Q), SourceTree Q ∧
  Witness Q i j

theorem mark (o : OrderD) (t : Witness Q i j) :
    R5KWorlds.rank Q i.val = mass o ∧ ∀ n, Shared o (R5KWorlds.rank Q) Q i.val n := by
  letI := o
  have e := ((witness_iff o).mp t).1
  have w := R5KPriceRanks.Moving.highMass o
  have h := R5KIndexedHost.lowerZeta.trans (R5KFixedTests.range.2.1.trans
    (R5KFixedTests.range.2.2.1.trans (R5KIndexedHost.belowOmega.trans w)))
  have r := R5KIndexedHost.rankUpper (P:=Q) i
  rw [show @typein _ (R5KFairBoundary.rel Q) Q.wo i = mass o from e,
    R5KIndexedHost.absorb h.le] at r
  have v := r.antisymm (e.ge.trans (R5KIndexedHost.rankLower (P:=Q) i))
  exact ⟨v,canonical.mpr (((upper o).trans (typein_lt_type _ _).le).trans_eq v.symm)⟩

theorem tested_iff (o : OrderD) : Tested ↔ ceiling o < κ := by
  constructor
  · rintro ⟨P,i,j,p,t⟩
    letI := P.wo
    exact (((witness_iff o).mp t).2.trans_lt (typein_lt_type _ _)).trans_le
      (Bare.otp_le p.1)
  intro h
  obtain ⟨P,Q,p,s,c⟩ := (obstruction_iff o).mpr h
  letI := P.wo
  have l := c.unique.symm.trans_lt (slice_lt s)
  obtain ⟨j,u⟩ := typein_surj (Prior P) l
  obtain ⟨i,v⟩ := typein_surj (Prior P) (((lt_add_iff_pos_right _).mpr omega0_pos).trans l)
  have t := (witness_iff o).mpr (show rank P i = mass o ∧ ceiling o ≤ rank P j from ⟨v,u.ge⟩)
  exact ⟨P,i,j,p,t⟩

#print axioms tested_iff
end R5KGraphCeiling
