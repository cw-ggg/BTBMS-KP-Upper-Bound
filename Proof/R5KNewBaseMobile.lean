import R5KNewBaseReflect
import R5KFairMobileSepRow
/- The finite board and trace argument specialize the proofs in
   R5KFairMobileBody, Align, Trace, Model and Exit to the new base. -/
set_option autoImplicit false
noncomputable section
namespace R5KNewBase.Mobile
open Function R5KFairCompile R5KLogic R5KLowerGap
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairMobile

def body : Body := fun _ _ x y => R (decode x) (decode y)

theorem body_low : Low body := by
  intro v h x y c
  unfold body
  rw [← encode_decode x,← encode_decode y,decode_encode,decode_encode]
  cases decode x with
  | inl => intro _ _ _ m; cases m
  | inr p =>
    cases decode y with
    | inl => exact False.elim
    | inr q =>
      simp only [R,Below,R5KFairMobile.support,below_iff]
      intro a b
      have le : p.key ≤ q.key := (Point.lt.mp a).elim le_of_lt fun e => e.1.le
      exact lt_of_le_of_lt (by
        rcases le.lt_or_eq with j|j
        · change p.key.code < q.key.code at j
          exact (Prod.Lex.lt_iff.mp j).elim le_of_lt fun e => e.1.le
        rw [j]) b

theorem body_full : Full body := by
  intro v h x c e
  unfold body
  rw [← encode_decode x,decode_encode]
  rw [← encode_decode x] at e
  generalize decode x = u at e ⊢; cases u with
  | inl => trivial
  | inr p =>
    change p < Point.mk ⟨[c]⟩ 0
    apply Point.lt.mpr; left
    apply Prod.Lex.lt_iff.mpr; left
    change p.key.names.maximum < [c].maximum
    rw [List.maximum_singleton,← below_iff,← R5KFairMobile.support]; exact e

variable {n : ℕ} {w : World} {s : Pairs}

theorem atomic {i j : U} {x y : Obj} (b : Board n w s)
    (a : Aligns s i (decode x)) (c : Aligns s j (decode y)) :
    (i = j ↔ x = y) ∧ (R (R5KFairMobile.embed i) (R5KFairMobile.embed j) ↔ R (decode x) (decode y)) := by
  have inj : Injective decode := LeftInverse.injective encode_decode
  rw [← inj.eq_iff (a := x) (b := y)]
  generalize decode x = u at a ⊢; generalize decode y = v at c ⊢
  cases i <;> cases u <;> cases j <;> cases v <;> simp only [Aligns] at a c <;>
    first | contradiction | subst_vars; simp [R5KFairMobile.embed,R]
  have h := b.toFit.weaken (Nat.zero_le _)
  have e := h.highEq a c
  simpa only [Point.high_zero,Point.mk.injEq,true_and] using And.intro e (h.highLt _ a _ c)

variable {α : Type} {n k L : ℕ} {w v : World} {f : X → X} {s : Pairs} {A : N α}
  {l r : List α} {σ : α → U} {τ : α → Obj} {o : OrderD} {ρ : Valuation}

theorem exclude (j : Link k w A.params σ τ) (h : N.Holds V σ A) :
    ¬Trace body o ρ L k w (A.map τ) := by
  induction k generalizing α w with
  | zero => simp [Trace]
  | succ k ih =>
    intro t
    cases A with
    | atom a e x y =>
      rw [N.map] at t
      have same {v : World} {f : X → X} {n : ℕ} (p : Keep w v n f) :
          Mem V (σ x) (σ y) ↔ body v (H body o ρ v) (shift f (τ x)) (shift f (τ y)) := by
        obtain ⟨_,b,h⟩ := j.move p
        exact (atomic b (h x List.mem_cons_self) (h y (List.mem_cons_of_mem _ List.mem_cons_self))).2
      obtain ⟨_,b,h'⟩ := j
      have eq := (atomic b (h' x List.mem_cons_self) (h' y (List.mem_cons_of_mem _ List.mem_cons_self))).1
      cases e <;> cases a
      · obtain ⟨_,_,p,_,_,m⟩ := t; exact h ((same p).mpr m)
      · obtain ⟨_,_,p,m⟩ := t; exact m ((same p.toKeep).mp h)
      · rw [Trace] at t; exact h (eq.mpr t)
      rw [Trace] at t; exact t (eq.mp h)
    | bin a D C =>
      have go {Z : N α} (sub : Z.params ⊆ (N.bin a D C).params) (u : N.Holds V σ Z)
          {v : World} {f : X → X} (p : Step o ρ w v L k f) :
          ¬Trace body o ρ L k v ((Z.map τ).map (shift f)) := by
        rw [N.map_map]; exact ih ((j.next sub).move p.toKeep) u
      rw [N.map] at t
      cases a
      · rw [Trace] at t
        change N.Holds V σ D ∨ N.Holds V σ C at h
        rcases h with h|h
        · obtain ⟨_,_,p,m⟩ := t _ (.inl rfl); exact go (by simp [N.params]) h p m
        obtain ⟨_,_,p,m⟩ := t _ (.inr rfl); exact go (by simp [N.params]) h p m
      obtain ⟨_,_,p,m|m⟩ := t
      · exact go (by simp [N.params]) h.1 p m
      exact go (by simp [N.params]) h.2 p m
    | quant a P =>
      rw [N.map] at t
      cases a
      · obtain ⟨_,_,x,p,m,r⟩ := t
        rw [N.map_map,Option.map_comp_map,← extend_inst] at r
        obtain ⟨_,b,h'⟩ := j.move p.toKeep
        obtain ⟨u,_,sub,d,e⟩ := b.back m
        apply ih _ (h u) r
        refine ⟨_,d,?_⟩
        rintro (_|i) l
        · exact e
        exact (h' i ((N.mem_quant ..).mpr l)).sub sub
      obtain ⟨u,r⟩ := h
      obtain ⟨_,b,h'⟩ := j
      obtain ⟨x,_,a,sub,d,e⟩ := b.forth u
      have j' : Link k w P.params (extend σ u) (extend τ x) := by
        refine ⟨_,d,?_⟩
        rintro (_|i) l
        · exact e
        exact (h' i ((N.mem_quant ..).mpr l)).sub sub
      rw [Trace] at t
      obtain ⟨_,_,p,m⟩ := t x a
      rw [← extend_inst,N.map_map] at m
      exact ih (j'.move p.toKeep) r m

theorem closed (a : ∀ i, Avail w (τ i)) (j : Link k w A.params σ τ) (h : N.Holds V σ A)
    (l : Lose o ρ w) (pay : Pay w (bank L k)) (d : A.depth ≤ L) (b : A.depth < k) :
    ¬No body o ρ w (A.map τ) := fun n => exclude j h (track _ l pay d b a n)


theorem extra_lt (i j : ℕ) : Mem V (extra i) (extra j) ↔ value i < value j := by
  change (⟨⟨[]⟩,i⟩ : Point) < ⟨⟨[]⟩,j⟩ ↔ _
  rw [Point.lt]; simp [Point.val]

theorem base_acc (i : ℕ) : Acc (Mem V) (R5KFairMobile.base i) := by
  induction i using R5KNewBase.wf.induction with
  | h i ih =>
    constructor
    rintro (j|j) e
    · exact ih j e
    exact e.elim

theorem wf : WellFounded (Mem V) := by
  constructor
  rintro (i|i)
  · exact base_acc i
  induction i using (Ordinal.lt_wf.onFun (f := value)).induction with
  | h i ih =>
    constructor
    rintro (j|j) e
    · exact base_acc j
    exact ih j ((extra_lt ..).mp e)

theorem ext {x y : U} (h : ∀ t, Mem V t x ↔ Mem V t y) : x = y := by
  rcases x with i|i <;> rcases y with j|j
  · exact congrArg R5KFairMobile.base (R5KNewBase.ext fun t => h (R5KFairMobile.base t))
  · exact (wf.irrefl.irrefl (R5KFairMobile.base i) ((h (R5KFairMobile.base i)).mpr trivial)).elim
  · exact (wf.irrefl.irrefl (R5KFairMobile.base j) ((h (R5KFairMobile.base j)).mp trivial)).elim
  rcases lt_trichotomy (value i) (value j) with l|e|l
  · exact (wf.irrefl.irrefl (extra i) ((h (extra i)).mpr ((extra_lt ..).mpr l))).elim
  · exact congrArg extra (blockEnum.injective (Subtype.ext e))
  exact (wf.irrefl.irrefl (extra j) ((h (extra j)).mp ((extra_lt ..).mpr l))).elim

theorem good : NumberSet V (R5KFairMobile.base 0) ∧ Head.Ord V (R5KFairMobile.base 1) ∧ ¬Index.Zero V (R5KFairMobile.base 1) := by
  have s := absolute Small.good.mat (seed 0 1)
  simp (disch := decide) only [Real,R5KNewBase.Real,Small.spec,comp_apply,seed,update_self,update_of_ne] at s
  exact s.mpr R5KNewBase.good

abbrev empty := R5KFairMobile.base (R5KNewBase.num 0)

theorem no_pair (x y : U) : ¬Graph.Pair V empty x y := by
  rintro ⟨s,_,_,_,h⟩
  have z := (h s).mpr (.inl rfl)
  cases s with
  | inl i => exact R5KNewBase.empty i z
  | inr => exact z.elim

theorem test (x : U) : ¬Graph.Surj V x (R5KFairMobile.base 0) (R5KFairMobile.base 1) := by
  cases x with
  | inl i =>
    have s := absolute Small.surjection.mat (update (seed 0 1) 2 i)
    simp (disch := decide) only [Real,R5KNewBase.Real,Small.spec,comp_apply,seed,update_self,update_of_ne] at s
    exact fun h => R5KNewBase.no_test i (s.mp h)
  | inr =>
    intro h
    obtain ⟨_,_,_,p⟩ := h.1.1 empty trivial
    exact no_pair _ _ p


variable {k i L : ℕ} {w : World} {x : Obj} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}

theorem good_closed (l : Lose o ρ w) (pay : Pay w (bank L k))
    (d : size Small.good.form ≤ L) (b : size Small.good.form < k) :
    ¬No body o ρ w (tr (seed (atom 0) (atom 1)) true Small.good.form) := by
  have h : N.Holds V (seed (R5KFairMobile.base 0) (R5KFairMobile.base 1)) (tr id true Small.good.form) := by
    simpa [tr_small_real Small.good.mat,Small.spec,seed] using good
  have j : Link k w (tr id true Small.good.form).params (seed (R5KFairMobile.base 0) (R5KFairMobile.base 1))
      (seed (atom 0) (atom 1)) := ⟨_,startBoard ..,fun i _ => seed_align _ i⟩
  simpa only [tr_map,comp_id] using closed (R5KFairFamilies.seed_ready w) j h l pay d b

theorem test_closed (a : Avail w x) (l : Lose o ρ w) (pay : Pay w (bank L k))
    (d : size Small.surjection.form ≤ L) (b : size Small.surjection.form < k) :
    ¬Yes body o ρ w (tr (update (seed (atom 0) (atom 1)) 2 x) true Small.surjection.form) := by
  obtain ⟨u,s,_,r,e⟩ := (startBoard (k+1) w).back a
  let τ := update (seed (atom 0) (atom 1)) 2 x
  let σ := update (seed (R5KFairMobile.base 0) (R5KFairMobile.base 1)) 2 u
  let A := tr id true (.neg Small.surjection.form)
  have av (j) : Avail w (τ j) := by
    by_cases m : j = 2
    · simpa [τ,m] using a
    rw [show τ j = _ from update_of_ne m _ _]; exact R5KFairFamilies.seed_ready w _
  have j : Link k w A.params σ τ := by
    refine ⟨s,r,fun j _ => ?_⟩
    by_cases m : j = 2
    · simpa [τ,σ,m] using e
    simpa only [σ,τ,update_of_ne m] using seed_align s j
  have t : N.Holds V σ A := by
    unfold A; rw [tr_small_real (Matrix.neg Small.surjection.mat)]
    simpa [Formula.Real,Small.spec,σ,seed] using test u
  intro h
  apply closed av j t l pay _ _
  · unfold A; rw [tr_map,comp_id,No,tr_dual,R5KLogic.tr]; exact h
  · simpa only [A,depth_tr,szNeg] using (show size (.neg Small.surjection.form) ≤ L from by simpa using d)
  simpa only [A,depth_tr,szNeg] using (show size (.neg Small.surjection.form) < k from by simpa using b)

end R5KNewBase.Mobile
