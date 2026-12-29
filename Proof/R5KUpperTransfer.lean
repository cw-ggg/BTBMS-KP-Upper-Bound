import R5KUpperReflect

/-! Restrict the realization to the transitive layer below the root. Birth
numbers of later objects need no external well-foundedness or ordinal rank. -/
set_option autoImplicit false
namespace R5KUpper
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic R4Forest
variable {X J : Type} [LinearOrder J] {i : J} {V : Relation X} {b : X → J}
  {Q : Declared.Order}

theorem acc_of_strict (w : IsWellOrder Below (· < ·))
    {e : Set.Iio i → Below} (inc : StrictMono e) : Acc (· < ·) i := by
  have localWF : WellFounded ((· < ·) : Set.Iio i → Set.Iio i → Prop) :=
    (w.wf.onFun (f := e)).mono (fun _ _ h => inc h)
  refine .intro i fun j hj => ?_
  exact Acc.of_downward_closed (fun x : Set.Iio i => x.val)
    (fun {x y} l => ⟨⟨y,lt_trans l x.property⟩,rfl⟩) ⟨j,hj⟩ (localWF.apply _)

def Realized (Q : Declared.Order) (τ : Ordinal.{0}) : Prop :=
  ∃ (U : Type) (W : Relation U) (r : U → Ordinal.{0}) (σ : ℕ → U),
    Ext W ∧ Birth W r ∧ r (σ 0) < τ ∧ (matrix Q).Real W (fun _ => True) σ (fun _ _ => False)

theorem through_witness (ext : Ext V) (birth : Birth V b) {z : X} (good : root V Q z) :
    ∃ (U : Type) (W : Relation U) (r : U → Set.Iic (b z)) (σ : ℕ → U),
      Ext W ∧ Birth W r ∧ (matrix Q).Real W (fun _ => True) σ (fun _ _ => False) := by
  let U := {x : X // b x ≤ b z}
  let emb : U ↪ X := Function.Embedding.subtype _
  let W : Relation U := fun n x y => V n (emb x) (emb y)
  let a : U := ⟨z,le_rfl⟩
  let r : U → Set.Iic (b z) := fun x => ⟨b x.val,x.property⟩
  have down (x : U) (y : X) (m : Mem V y (emb x)) : ∃ t, emb t = y :=
    ⟨⟨y,(birth m).le.trans x.property⟩,rfl⟩
  refine ⟨U,W,r,fun _ => a,?_,?_,?_⟩
  · intro x y agree
    apply emb.injective
    apply ext
    intro t
    constructor
    · intro m
      obtain ⟨u,rfl⟩ := down x t m
      exact (agree u).mp m
    intro m
    obtain ⟨u,rfl⟩ := down y t m
    exact (agree u).mpr m
  · intro x y m
    exact birth m
  · have src := (matrix_real (V := V) Q (fun _ => z) (fun _ _ => False)).mpr good
    exact ((bounded_matrix Q).absolute emb (fun _ _ => Iff.rfl) down (fun _ => rfl)).mpr src

theorem restrict_root (ext : Ext V) (birth : Birth V b) {z : X} (low : b z < i)
    (good : root V Q z) (w : IsWellOrder Below (· < ·)) {e : Set.Iio i → Below}
    (inc : StrictMono e) : Realized Q (strictRank w) := by
  letI := w
  obtain ⟨U,W,r,σ,ex,br,truth⟩ := through_witness ext birth good
  let point (x : U) := e ⟨(r x).val,(r x).property.trans_lt low⟩
  refine ⟨U,W,fun x => Ordinal.typein (· < ·) (point x),σ,ex,?_,Ordinal.typein_lt_type _ _,truth⟩
  exact fun _ _ m => (Ordinal.typein_lt_typein _).mpr (inc (br m))

theorem Packet.realize (packet : Packet Q) (w : IsWellOrder Below (· < ·)) :
    Realized Q (strictRank w) := by
  obtain ⟨X,J,H,oj,oh,V,b,C,R,h,s,ext,birth,layers,rules,p,e,inc⟩ := packet
  obtain ⟨_,k,q⟩ := root_of_record birth layers rules p (acc_of_strict w inc)
  exact restrict_root ext birth k q w inc

theorem Packet.strict (packet : Packet Q) (w : IsWellOrder Below (· < ·)) :
    Q.otp < strictRank w := by
  obtain ⟨_,_,b,σ,ext,birth,bd,m⟩ := packet.realize w
  obtain ⟨_,_,l,s⟩ := (ordinal_readback Q ext b birth σ _ m).1
  exact (l.trans_lt s).trans bd

theorem upper (w : IsWellOrder Below (· < ·)) (build : Compile Packet) :
    Bare.pto Schema.KNamed ≤ strictRank w := by
  apply upper_of_roots
  intro Q F fin sub p
  obtain ⟨X,V,b,σ,ext,birth,bd,m⟩ := (build Q F fin sub p).realize w
  exact ⟨X,V,b,σ,ext,birth,bd.le,m⟩

theorem equality (programs : Programs) (build : Compile Packet) :
    Bare.pto Schema.KNamed = strictRank (belowWO programs.closedWO) :=
  le_antisymm (upper _ build) programs.lower_K

theorem equality_of_exact (perIndex : ∀ k, ∃ P, Histories.Exact k P ∧ Tested P)
    (build : Compile Packet) : ∃ w : IsWellOrder Below (· < ·), Bare.pto Schema.KNamed = strictRank w := by
  obtain ⟨w,le⟩ := Histories.lower_K perIndex
  exact ⟨w,le_antisymm (upper w build) le⟩

#print axioms Packet.realize
#print axioms Packet.strict
#print axioms upper
#print axioms equality
#print axioms equality_of_exact
end R5KUpper
