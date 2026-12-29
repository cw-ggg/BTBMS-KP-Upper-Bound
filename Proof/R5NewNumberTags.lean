import R5NewClockAtoms
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewNumber
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open R5NewClock.Proof R5NewClock.Proof.Pool R5TranslateVerified
open R5TranslateEnd (mark)
variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {L : Obj D → Obj D → Prop}
    {g : Obj D} {p q x y k : M.N}

structure Tags (R : RawModel M.pred) (A : Frame W) (B : Bool → Obj D)
    (V : Obj D → Obj D → Obj D → Prop) where
  N : M.N → Obj D
  X : A.view.R → Obj D
  inj : Function.Injective N
  num_in : ∀ i, mem (N i) (B false)
  real : ∀ r, mem (X r) (B false)
  localN : LocalRelation W (fun a b => ∃ i, a = natObj D i ∧ b = N i)
  gateN : ∀ z, mem z (B false) → (V (natObj D (num R 0)) z z ↔ ∃ i, z = N i)
  gateX : ∀ z, mem z (B false) → (V (natObj D (num R 1)) z z ↔ ∃ r, z = X r)
  member : ∀ i r, V (natObj D (num R 3)) (N i) (X r) ↔ mem (natObj D i) r.val
  run : ∀ k i j, V (natObj D (mark R k)) (N i) (N j) ↔
    ∃ f, R5UpperKB.Machine.Yes R R5TranslateEval.P k i j f

abbrev Table (R : RawModel M.pred) (A : Frame W) (B F : Bool → Obj D) (g : Obj D)
    (V : Obj D → Obj D → Obj D → Prop) (L : Obj D → Obj D → Prop) :=
  Equations R (domain F) g (atoms R A B F V L) (change B F)

end R5NewNumber
