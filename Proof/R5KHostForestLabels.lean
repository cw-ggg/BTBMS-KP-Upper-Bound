import R5KHostForestBlock
import R5KUniformReview

/-! 任意合格标签可在原码、原行上单独取出，并带 K 证明。 -/
set_option autoImplicit false
noncomputable section
namespace R5KHostForest
open OneY.PairPTO OneY.PairPTO.ACA Calibration OmegaY.PTO.Gap
open Ordinal R5KFullRoute R5KUniformSource R5KFairOrdinary
open R5KSeedSource (tag sorted sorted_otp sorted_proof std_domain)
open scoped Classical Ordinal

structure Piece (a : ℕ) where
  good : test a
  seq : Declared.Order
  tree : SourceTree seq
  same : seq.rel = host.rel
  rows : ∀ i, inside seq i ↔ key i = a

variable {a b n : ℕ} {T : Presentation} {x : O}

def extract (v : test a) : Piece a := by
  let U := (valid _ v).choose
  obtain ⟨e,p⟩ := (valid _ v).choose_spec
  have u : tag a.unpair.1 U.index = a := by rw [tag,show indexOf U.index = _ from e,Nat.pair_unpair]
  exact ⟨v,sorted U a.unpair.1,source (sorted_proof _ _ p),rfl,
    fun i => (std_domain _ _ _).trans (by rw [u])⟩

def Piece.into (s : Piece a) : Prior s.seq ↪r Prior host where
  toFun i := ⟨i.val,(link.agree _).mpr (show test (key i.val) from
    ((s.rows _).mp i.property).symm ▸ s.good)⟩
  inj' := fun _ _ h => Subtype.ext (congrArg (fun i : Row host => i.val) h)
  map_rel_iff' := by
    intro i j
    change standard host.rel i.val j.val ↔ standard s.seq.rel i.val j.val
    rw [s.same]

theorem Piece.size (s : Piece (stamp n T.index)) (k : NoSearch T.index) : s.seq.otp = T.otp := by
  letI := T.wo
  letI := s.seq.wo
  let U := (valid _ s.good).choose
  have e : indexOf U.index = indexOf (Raw.bit T.index) := by
    exact (valid _ s.good).choose_spec.1.trans (by simp [stamp,tag])
  have v : U.lt = T.lt := by rw [← standard_order U,e,bitRelation _ k,standard_order]
  let t := Nat.pair n (indexOf T.index)
  have h (i) : inside s.seq i ↔ inside (sorted U t) i :=
    (s.rows i).trans ((by simp [stamp,tag,e,t,key] : key i = stamp n T.index ↔
      i.unpair.1 = tag t U.index).trans (std_domain _ _ _).symm)
  let g : Prior s.seq ≃r Prior (sorted U t) := {
    toFun i := ⟨i.val,(h _).mp i.property⟩
    invFun i := ⟨i.val,(h _).mpr i.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := by
      intro i j
      change standard host.rel i.val j.val ↔ standard s.seq.rel i.val j.val
      rw [s.same] }
  letI := (sorted U t).wo
  letI := U.wo
  exact (type_eq.mpr ⟨g⟩).trans ((sorted_otp U t).trans
    (type_eq.mpr ⟨⟨Equiv.refl _,fun {i j} => by change T.lt i j ↔ U.lt i j; rw [v]⟩⟩))

structure Family (x : O) where
  prog : Presentation
  ns : NoSearch prog.index
  proof : provable (Declared.ofFull prog)
  size : prog.otp = x

def family (lo : ω ≤ x) (hi : x < κ) : Family x := by
  let r := exactProgram lo hi
  exact ⟨_,r.choose_spec.1,r.choose_spec.2.1,r.choose_spec.2.2⟩

abbrev Family.label (t : Family x) (n : ℕ) := stamp n t.prog.index

theorem Family.late (t : Family x) (k : ℕ) :
    ∃ n, k < n ∧ k < t.label n ∧ Derivation.accepts n (Syntax.lastWO t.prog.index) ∧
      test (t.label n) ∧ (∀ i, inside host (Nat.pair (t.label n) i)) ∧
      ∃ s : Piece (t.label n), s.seq.otp = x := by
  obtain ⟨j,u⟩ := (R5KUniformReview.actual t.prog t.ns).mp t.proof
  have v : test (t.label j) := by simpa [Live,key] using (link.agree _).mp (u 0)
  obtain ⟨n,l,h⟩ := R5KHostAddress.long_ticket ((stamp_test _ _ t.ns).mp v) k
  have p := (stamp_test _ _ t.ns).mpr h
  exact ⟨n,l,l.trans_le ((Nat.left_le_pair ..).trans (Nat.left_le_pair ..)),h,p,
    fun i => (link.agree _).mpr (by simpa [Live,key] using p),extract p,
    ((extract p).size t.ns).trans t.size⟩

theorem Piece.join (s : Piece a) (t : Piece b) (l : a < b) :
    ∃ Q, SourceTree Q ∧ Q.rel = host.rel ∧ Q.otp = s.seq.otp + t.seq.otp ∧
      ∀ i, inside Q i ↔ key i = a ∨ key i = b := by
  have h : R5KSeedSource.Split s.seq t.seq b :=
    ⟨s.same,t.same,fun i v => ((s.rows i).mp v).trans_lt l,fun i v => ((t.rows i).mp v).ge⟩
  obtain ⟨Q,r,g,e,d⟩ := h.combine s.tree.1 t.tree.1
  exact ⟨Q,g,r,e,fun i => (d i).trans (or_congr (s.rows i) (t.rows i))⟩

theorem Piece.unapproved (s : Piece a) (h : A ≤ s.seq.otp) : ¬R5KHostAddress.Approved a := by
  intro v
  letI := s.seq.wo
  let g := R5KHostAddress.guide v.2
  let f (i : Row s.seq) : R5KHostAddress.Chosen := ⟨s.into i,by
    change R5KHostAddress.Approved (key i.val)
    rwa [(s.rows _).mp i.property]⟩
  have lab (i) : R5KHostAddress.label (f i) = a := (s.rows _).mp i.property
  have k (i) : R5KHostAddress.loc (f i) < g.size := by
    have z (r t : ℕ) (d : R5KHostAddress.Eligible r) (p : R5KHostAddress.Eligible t)
        (l : r = t) : (R5KHostAddress.guide d).size = (R5KHostAddress.guide p).size := by
      subst t; rfl
    exact ((R5KHostAddress.localChart (f i)).chart.bound _).trans_eq
      (z _ _ _ _ (congrArg (fun t : ℕ => t.unpair.2) (lab i)))
  have c (i) : typein (Prior s.seq) i ≤ R5KHostAddress.loc (f i) := by
    induction i using s.seq.wo.wf.induction with
    | h i ih =>
      apply le_of_forall_lt
      intro α l
      obtain ⟨j,rfl⟩ := typein_surj (Prior s.seq) (l.trans (typein_lt_type _ _))
      have p := (typein_lt_typein _).mp l
      exact (ih j p).trans_lt (R5KHostAddress.inside_block _ _ ((lab j).trans (lab i).symm)
        (s.into.map_rel_iff.mpr p))
  obtain ⟨i,t⟩ := typein_surj (Prior s.seq) ((g.low.trans_le (min_le_right ..)).trans_le h)
  exact (k i).not_ge (t.ge.trans (c i))

end R5KHostForest
