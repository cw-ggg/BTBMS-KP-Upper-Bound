import R5KSeedSourceBlock

/-! 每个全域真源都可用同一程序重新呈示。 -/
set_option autoImplicit false
noncomputable section
namespace R5KSeedSource
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration Geo OmegaY.PTO Gap
open OneY.PairPTO.ACA.Second Thin Reduct GapStudy.Separation R5KFullRoute Ordinal
open scoped Classical

variable (T : Presentation) (t : ℕ)

abbrev dom := domain (tag t T.index) T.index

theorem std_match (i j : ℕ) : matchesAt RawModel.standardModel (tag t T.index) T.index i j := by
  unfold matchesAt num
  change ∃ v, v ∈ machine.eval (Nat.pair (Sentence.num Raw.standardModel _) (Nat.pair i j)) ∧
    v ∈ T.index.eval (Nat.pair i j)
  rw [Sentence.num_nat,machine,machine_exists.choose_spec,T.computes]
  exact ⟨_,Part.mem_some _,Part.mem_some _⟩

theorem std_domain (x : ℕ) : Descent.inside standard (dom T t) x ↔
    x.unpair.1 = tag t T.index := by
  obtain ⟨b,i,rfl⟩ : ∃ b i, Nat.pair b i = x := ⟨_,_,Nat.pair_unpair x⟩
  rw [Nat.unpair_pair]
  exact (admitted RawModel.standardModel _ _ b i).trans
    ((and_iff_left (fun j _ => ⟨std_match T t i j,std_match T t j i⟩)).trans
      (by change (b = Sentence.num Raw.standardModel _) ↔ _; rw [Sentence.num_nat]))

theorem std_edge {x y : ℕ} (hx : Descent.inside standard (dom T t) x)
    (hy : Descent.inside standard (dom T t) y) : standard relation x y ↔
      T.lt x.unpair.2 y.unpair.2 := by
  obtain ⟨a,i,rfl⟩ : ∃ a i, Nat.pair a i = x := ⟨_,_,Nat.pair_unpair x⟩
  obtain ⟨b,j,rfl⟩ : ∃ b j, Nat.pair b j = y := ⟨_,_,Nat.pair_unpair y⟩
  rw [Nat.unpair_pair,Nat.unpair_pair]
  exact (agreement RawModel.standardModel (b:=a) (i:=i) (d:=b) (j:=j) hx hy).trans
    (by rw [standard_order])

abbrev Line := {x // Descent.inside standard (dom T t) x}

def iso : (fun x y : Line T t => standard relation x.val y.val) ≃r T.lt where
  toFun x := x.val.unpair.2
  invFun i := ⟨Nat.pair (tag t T.index) i,(std_domain T t _).mpr (by simp)⟩
  left_inv x := Subtype.ext (by change Nat.pair (tag t T.index) x.val.unpair.2 = x.val; rw [← (std_domain T t _).mp x.property,Nat.pair_unpair])
  right_inv i := by simp
  map_rel_iff' := fun {x y} => (std_edge T t x.property y.property).symm

theorem decidable_domain : ComputablePred (Descent.inside standard (dom T t)) :=
  ((Primrec.eq.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.const (tag t T.index))).computablePred).of_eq fun x => (std_domain T t x).symm

theorem decidable_edge : ComputablePred (fun z : ℕ × ℕ =>
    Descent.restrict standard (dom T t) relation z.1 z.2) := by
  let p := (decidable_domain T t).decide
  let r := Computable.snd.comp Computable.unpair
  apply Computable.computablePred
  apply ((p.comp Computable.fst).cond ((p.comp Computable.snd).cond
    ((Declared.decidable_of_presentation T).decide.comp
      ((r.comp Computable.fst).pair (r.comp Computable.snd)))
    (Computable.const false)) (Computable.const false)).of_eq
  intro z
  by_cases x : Descent.inside standard (dom T t) z.1 <;>
    by_cases y : Descent.inside standard (dom T t) z.2 <;>
    simp [Descent.restrict,x,y]
  exact (std_edge T t x y).symm

def block : Declared.Order := by
  letI := T.wo
  exact ⟨dom T t,relation,decidable_domain T t,decidable_edge T t,
    (iso T t).toRelEmbedding.isWellOrder⟩

theorem block_otp : (block T t).otp = T.otp := by
  letI := T.wo
  letI := (block T t).wo
  exact type_eq.mpr ⟨iso T t⟩

variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

section Model
variable [LinearOrder N] [Zero N] (R : RawModel W)

theorem row_eq {x : N} (h : Descent.inside W (dom T t) x) :
    R.pair (num R (tag t T.index)) (R.right x) = x := by
  have u := (admitted R (tag t T.index) T.index (R.left x) (R.right x)).mp
    (by rw [R.pair_unpair]; exact h)
  rw [← u.1,R.pair_unpair]

theorem read_edge {x y : N} (h : Descent.inside W (dom T t) x)
    (k : Descent.inside W (dom T t) y) : W relation x y ↔ W (indexOf T.index) (R.right x) (R.right y) := by
  have l := row_eq T t R h
  have r := row_eq T t R k
  have e := agreement R (a:=tag t T.index) (c:=T.index)
    (l.symm ▸ h : Descent.inside W (dom T t) (R.pair _ (R.right x)))
    (r.symm ▸ k : Descent.inside W (dom T t) (R.pair _ (R.right y)))
  rwa [l,r] at e

include R in
theorem linear (l : IsStrictTotalOrder {x // Descent.inside W none x}
    (fun x y => W (indexOf T.index) x.val y.val)) :
    IsStrictTotalOrder {x // Descent.inside W (dom T t) x}
      (fun x y => W relation x.val y.val) := by
  let p (x : {x // Descent.inside W (dom T t) x}) : {x // Descent.inside W none x} :=
    ⟨R.right x.val,trivial⟩
  have e (x y : {x // Descent.inside W (dom T t) x}) := read_edge T t R (x:=x.val) (y:=y.val) x.property y.property
  exact { irrefl := fun x h => l.irrefl (p x) ((e x x).mp h)
          trans := fun x y z u v => (e x z).mpr (l.trans (p x) (p y) (p z) ((e x y).mp u) ((e y z).mp v))
          trichotomous := fun x y u v => Subtype.ext (by
            have g : R.right x.val = R.right y.val := congrArg Subtype.val
              (l.trichotomous (p x) (p y) (mt (e x y).mpr u) (mt (e y x).mpr v))
            exact (row_eq T t R x.property).symm.trans ((congrArg (R.pair _) g).trans
              (row_eq T t R y.property))) }
end Model

theorem induction_block [Nonempty N] (m : ModelOf paBase W D)
    (ind : Descent.OnDomain W D none (indexOf T.index)) :
    Descent.OnDomain W D (dom T t) relation := by
  intro Y hy prog x hx
  obtain ⟨O,ord,z,s,pred,_⟩ := m.pa
  obtain ⟨o,zero,R,eq⟩ := RawModel.of_raw O ord z s pred (m.ti_with hy)
  let f := R.pair (num R (tag t T.index))
  have a : Fn R.M f := by
    unfold f
    rw [R.p]
    exact (R.M.K _).pair R.M.idFn
  have b : Ad R.M Y := by rw [Ad,eq]; exact Definable.predicate _ _
  have d : Ad R.M (fun i => Descent.inside W (dom T t) (f i)) := R.relation _ a a
  have e := d.imp (b.subst a)
  rw [Ad,eq] at e
  have p (i) : R.right (f i) = i := R.right_pair _ _
  have all : ∀ i, Descent.inside W (dom T t) (f i) → Y (f i) := by
    refine fun i => ind _ (m.closed hy e) ?_ i trivial
    intro j _ ih h
    apply prog _ h
    intro k hk step
    have l := (read_edge T t R hk h).mp step
    rw [p] at l
    have g := ih (R.right k) trivial l
    rw [show f (R.right k) = k from row_eq T t R hk] at g
    exact g hk
  have u := all (R.right x)
  rw [show f (R.right x) = x from row_eq T t R hx] at u
  exact u hx

theorem transfer (pr : provable (Declared.ofFull T)) : provable (block T t) := by
  unfold provable at pr ⊢
  rw [Schema.same_wo,Bare.proof_iff (fun _ h => Schema.marked_first h)] at pr ⊢
  intro U _ V hyp
  obtain ⟨M,_⟩ := (Bare.plus_models 1).mp (Schema.blocks hyp 0)
  let H := M.toHeadData
  obtain ⟨_,g⟩ := Bare.named H
  letI : Nonempty (Num V) := g.frame.sorts.num
  have m := Bare.Reglue.arithmetic H
  obtain ⟨l,i⟩ := (Bare.valid_wo H _).mp (pr V hyp)
  obtain ⟨O,ord,z,s,pred,_⟩ := m.pa
  obtain ⟨_,hy⟩ := m.existsSet
  obtain ⟨o,zero,R,_⟩ := RawModel.of_raw O ord z s pred (m.ti_with hy)
  exact (Bare.valid_wo H _).mpr ⟨linear T t R l,induction_block T t m i⟩
#print axioms transfer
end R5KSeedSource
