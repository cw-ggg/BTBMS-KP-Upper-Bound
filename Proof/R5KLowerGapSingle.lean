import R5KLowerGapGraph

/-! A physical realization of the singleton fragment, and why it is too small. -/
set_option autoImplicit false
namespace R5KLowerGap.Single
open BTBMS R4Validity QB.History.Phys Ordinal
noncomputable section

abbrev X := WithTop (WithTop ℕ)
def b : X := ⊤
def a : X := ↑(⊤ : WithTop ℕ)
def slot (n : ℕ) : X := ↑(n : WithTop ℕ)

def state : X → Forest := WithTop.recTopCoe star
  (WithTop.recTopCoe (one (price 1 6)) (fun i => one (heightJ 1 (i+1))))

theorem mono : StrictMono slot := fun _ _ h => WithTop.coe_lt_coe.mpr (WithTop.coe_lt_coe.mpr h)
theorem before (n : ℕ) : slot n < a := WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)
theorem last : a < b := WithTop.coe_lt_top _

def edge (q : Key) (x y : X) :=
  (q ≤ top ∧ x = a ∧ y = b) ∨ (∃ i, q ≤ J i ∧ x = slot i ∧ x < y)

def graph : Graph b where
  a := ⟨a,last⟩
  edge := edge
  initial := .inl ⟨le_rfl,rfl,rfl⟩
  reflect := by
    rintro u v q i (⟨_,rfl,rfl⟩|⟨j,k,rfl,_⟩) _ lo
    · exact ⟨_,before i,.inr ⟨i,le_rfl,rfl,before i⟩⟩
    have h := mono (prices.lt_iff_lt.mp (lo.trans_le k))
    exact ⟨_,h,.inr ⟨i,le_rfl,rfl,h⟩⟩

/-- The edge really is paid by the relative key in column 1 of its source. -/
theorem paid {q : Key} {x y : X} (e : graph.edge q x y) :
    x < y ∧ ∃ H, state x = one H ∧ q ≤ relKey 1 H := by
  rcases e with ⟨t,rfl,rfl⟩|⟨i,t,rfl,k⟩
  · exact ⟨last,_,rfl,t⟩
  exact ⟨k,_,rfl,t⟩

theorem toTop : follow star (toPrep.take 10) = some (one (price 1 6)) := by
  apply follow_raw _ starStd
  simp only [star,price,one,enc_node,List.map_cons,List.map_nil,R4Validity.col,cell,enc_empty,
    List.replicate_succ,List.replicate_zero]
  decide +kernel

theorem fromTop : Reach (one (price 1 6)) prep := by
  have eq := prepare
  conv at eq => lhs; arg 2; rw [← List.take_append_drop 10 toPrep]
  rw [follow_append,toTop,Option.bind_some] at eq
  exact ⟨_,eq⟩

theorem clip {i j : ℕ} (l : i < j) : NonemptyReach (state (slot j)) (state (slot i)) := by
  let u := unitCol 1
  have pre : List.range (i+1) <+: List.range (j+1) := by
    induction j, l using Nat.le_induction with
    | base => rw [List.range_succ (n := i+1)]; exact List.prefix_append ..
    | succ j _ ih => rw [List.range_succ (n := j+1)]; exact ih.trans (List.prefix_append ..)
  have path : Reach (one (heightJ 1 (j+1))) (one (heightJ 1 (i+1))) := by
    apply reach_atom (generated _).1
    simp only [one,enc_node,List.map_cons,List.map_nil,R4Validity.col,cell]
    apply R4Prefix.AtomPrefix.inside
    apply R4Prefix.AtomPrefix.columns
    obtain ⟨t,eq⟩ := pre
    refine ⟨(t.map u).map R4Validity.col,?_⟩
    simp [heightJ,Tree.cols,columns,← eq,u]
  obtain ⟨s,h⟩ := path
  refine ⟨s,?_,h⟩
  rintro rfl
  have eq := Option.some.inj (show some _ = some _ from h)
  exact (heights 1 (Nat.succ_lt_succ l)).ne
    ((Prod.mk.inj (List.cons.inj (List.cons.inj (List.cons.inj (Tree.node.inj eq)).2).1).1).2.symm)

theorem below {x : X} (h : x < a) : ∃ i, x = slot i := by
  induction x using WithTop.recTopCoe with
  | top => exact (not_top_lt h).elim
  | coe x =>
    induction x using WithTop.recTopCoe with
    | top => exact (lt_irrefl a h).elim
    | coe i => exact ⟨i,rfl⟩

theorem casesX (x : X) : x = b ∨ x = a ∨ ∃ i, x = slot i := by
  induction x using WithTop.recTopCoe with
  | top => exact .inl rfl
  | coe x =>
    induction x using WithTop.recTopCoe with
    | top => exact .inr (.inl rfl)
    | coe i => exact .inr (.inr ⟨i,rfl⟩)

theorem path {x y : X} (lt : y < x) : NonemptyReach (state x) (state y) := by
  have p : NonemptyReach star prep := ⟨toPrep,by decide,prepare⟩
  rcases casesX x with rfl|rfl|⟨j,rfl⟩
  · rcases casesX y with rfl|rfl|⟨i,rfl⟩
    · exact (lt_irrefl _ lt).elim
    · exact ⟨toPrep.take 10,by decide,toTop⟩
    exact p.reach.then_pos (.single (expand_all (i+1)))
  · obtain ⟨i,rfl⟩ := below lt
    exact fromTop.then_pos (.single (expand_all (i+1)))
  obtain ⟨i,rfl⟩ := below (lt.trans (before j))
  exact clip (mono.lt_iff_lt.mp lt)

def restart : Restart b where
  born _ := 0
  active _ x e := e = state x
  root := rfl
  change := by
    intro s x E h _ y lt t _ _ _
    subst E
    refine ⟨?_,_,path lt,rfl⟩
    rcases casesX x with rfl|rfl|⟨i,rfl⟩ <;> intro eq <;> cases eq

/-- Rank of the second largest name, witnessed by all of its predecessors. -/
theorem position (o : IsWellOrder (Set.Iio b) (· < ·)) : Graph.pos o graph.a = omega0 := by
  letI := o
  let f (i : ℕ) : Set.Iio b := ⟨slot i,(before i).trans last⟩
  let e : PrincipalSeg ((· < ·) : ℕ → ℕ → Prop) ((· < ·) : Set.Iio b → Set.Iio b → Prop) := {
    toFun := f
    inj' := fun _ _ eq => mono.injective (congrArg Subtype.val eq)
    map_rel_iff' := mono.lt_iff_lt
    top := graph.a
    mem_range_iff_rel' := by
      intro x
      constructor
      · rintro ⟨i,rfl⟩; exact before i
      intro l
      obtain ⟨i,h⟩ := below (x := x.val) l
      exact ⟨i,Subtype.ext h.symm⟩ }
  exact (Ordinal.typein_top e).trans type_nat_lt

theorem missed : graph.edge (J 0) (slot 0) a ∧
    ¬∃ y : X, y < slot 0 := by
  refine ⟨.inr ⟨0,le_rfl,rfl,before _⟩,?_⟩
  rintro ⟨y,h⟩
  obtain ⟨i,rfl⟩ := below (h.trans (before _))
  exact (Nat.not_lt_zero i) (mono.lt_iff_lt.mp h)

open OmegaY.PTO.Gap.Thin GapStudy.Separation OneY.PairPTO

theorem above : omega0 < Bare.pto Schema.KNamed := by
  have low : seedRank 3 ≤ Bare.pto Schema.KNamed :=
    (Bare.global_lower (by decide : 0 < 2)).trans
      (Bare.pto_le fun _ p => Bare.otp_le (Schema.global_to_K (k := 1) p))
  have pos : (1 : Ordinal) ≤ seedRank 2 := by
    rw [← show Order.succ (0 : Ordinal) = 1 from zero_add _]
    exact Order.succ_le_iff.mpr
      (bot_le.trans_lt (seedRank_strict (by decide : 0 < 2)))
  have le := opow_le_opow_right omega0_pos pos
  rw [opow_one,seed_fixed (by decide : 0 < 1)] at le
  exact le.trans_lt ((seedRank_strict (by decide : 2 < 3)).trans_le low)

theorem notCompiled (ac : Acc BTBMS.Std.lt tip) : ¬ graph.Compiled ac restart := by
  rintro ⟨_,A,c⟩
  exact above.not_ge ((Graph.named A c).trans_eq (position _))

#print axioms path
#print axioms position
#print axioms notCompiled
end
end R5KLowerGap.Single
