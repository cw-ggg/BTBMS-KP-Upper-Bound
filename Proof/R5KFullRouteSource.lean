import R5KFullRouteErase

/-! Genuine K trees at and below the limit of finite erasures. -/
set_option autoImplicit false
noncomputable section
namespace R5KFullRoute
open R5KLowerRestart R5KLowerRestart.FairRun R5KLogic R5KFairSimultaneous
open Ordinal OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin GapStudy.Separation
open OneY.PairPTO.ACA.Second R4Logic R5KLowerGap
variable {Q P : Declared.Order} {o : OrderD}

abbrev κ := Bare.pto Schema.KNamed
abbrev ceiling (o : OrderD) := mass o + omega0

def SourceTree (Q : Declared.Order) := provable Q ∧
  ∃ F, Essential Q F ∧ ∃ (d : Tree F false true [goal Q]) (m : ℕ),
    2 ≤ m ∧ d.height+1 < m ∧ d.cuts < m

theorem source (p : provable Q) : SourceTree Q := by
  obtain ⟨F,d,_,f,s,_⟩ := finite_budget (root_of_proof Q p)
  obtain ⟨G,_,e⟩ := minimize_source f s ⟨d⟩
  obtain ⟨u⟩ := e.proof
  exact ⟨p,G,e,u,u.budget,u.bounds⟩

theorem script_lt (s : graph.Script o Q) : Q.otp < mass o := by
  letI := o
  obtain ⟨_,A,r,n,k,t,start⟩ := s
  obtain ⟨p,v,l,m,e⟩ := graph.pair n
  have inc : StrictMono (Graph.pos o) := fun _ _ h => (typein_lt_typein _).mpr h
  exact ((Arena.read r inc t (start p v l e)).trans
    (Order.succ_le_iff.mpr (inc m))).trans_lt (typein_lt_type _ graph.a)

theorem script_handles (s : graph.Script o Q) : Handles Q := (exact o).mpr (script_lt s).le

def Slice (Q P : Declared.Order) := P.rel = Q.rel ∧ SourceTree P ∧
  ∃ i : Row Q, ∀ x, inside P x ↔ inside Q x ∧ OneY.PairPTO.ACA.standard Q.rel x i.val

theorem slice (p : provable Q) {α : Ordinal.{0}} (l : α < Q.otp) :
    ∃ P, Slice Q P ∧ P.otp = α := by
  letI := Q.wo
  obtain ⟨i,h⟩ := typein_surj (Prior Q) l
  obtain ⟨P,k,r,t,w⟩ := R5KFairBoundary.cut p i
  exact ⟨P,⟨k,source r,i,w⟩,t.trans h⟩

theorem slice_lt (s : Slice Q P) : P.otp < Q.otp := by
  obtain ⟨same,_,x,h⟩ := s
  letI := Q.wo
  letI := P.wo
  let e (y : Row P) : {z : Row Q // Prior Q z x} :=
    ⟨⟨y.val,((h _).mp y.property).1⟩,((h _).mp y.property).2⟩
  let r := Subrel (Prior Q) (fun z => Prior Q z x)
  have inc (y z : Row P) (l : Prior P y z) : r (e y) (e z) := by
    change OneY.PairPTO.ACA.standard P.rel y.val z.val at l
    rw [same] at l; exact l
  exact ((RelEmbedding.ofMonotone e inc).ordinal_type_le.trans_eq
    (type_subrel (Prior Q) x)).trans_lt (typein_lt_type _ _)

/-- A single host, with the very same relation code for all its cuts. -/
structure Critical (o : OrderD) (Q : Declared.Order) : Prop where
  tree : SourceTree Q
  failure : ∀ n, ¬Erase Q n
  every : ∀ P, Slice Q P → ∃ n, Erase P n
  separate : ∃ P, Slice Q P ∧ Handles P ∧ ¬graph.Script o P
  sharp : ∀ n, ∃ P, Slice Q P ∧ Erase P n ∧ ∀ k, Erase P k → n ≤ k

theorem critical (s : SourceTree Q) (e : Q.otp = ceiling o) : Critical o Q := by
  refine ⟨s,fun n d => e.not_lt ((finite_iff o s.1).mp ⟨n,d⟩),?_,?_,?_⟩
  · exact fun P u => (finite_iff o u.2.1.1).mpr ((slice_lt u).trans_eq e)
  · obtain ⟨P,u,t⟩ := slice s.1 (((lt_add_iff_pos_right _).mpr omega0_pos).trans_eq e.symm)
    exact ⟨P,u,(exact o).mpr t.le,fun d => t.not_lt (script_lt d)⟩
  intro n
  obtain ⟨P,u,t⟩ := slice s.1 ((add_lt_add_right (natCast_lt_omega0 n) (mass o)).trans_eq e.symm)
  refine ⟨P,u,erased o u.2.1.1 t.le,?_⟩
  intro k d
  exact Nat.cast_le.mp ((isNormal_add_right (mass o)).strictMono.le_iff_le.mp (t.ge.trans (d.bound o)))

theorem Critical.unique (a : Critical o Q) : Q.otp = ceiling o := by
  refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)
  · intro l
    obtain ⟨P,s,e⟩ := slice a.tree.1 l
    exact e.not_lt ((finite_iff o s.2.1.1).mp (a.every _ s))
  intro l
  obtain ⟨n,d⟩ := (finite_iff o a.tree.1).mpr l
  exact a.failure n d

theorem at_failure (o : OrderD) (l : ceiling o < κ) : ∃ Q, Critical o Q := by
  obtain ⟨Q,p,e⟩ := R5KFairBoundary.spectrum l
  exact ⟨Q,critical (source p) e⟩

#print axioms critical
#print axioms Critical.unique
#print axioms at_failure
end R5KFullRoute
