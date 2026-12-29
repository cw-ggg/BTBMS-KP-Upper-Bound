import R5NewClockTags
import R5NewNumberTags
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

/-- 只取算术所需的两类个体和关系，无须族域上的附加条件。 -/
def ofClock {a : Obj D} (t : R5NewClock.Proof.Tags R A B V a) : R5NewNumber.Tags R A B V :=
  ⟨t.N,t.X,t.inj,t.num_in,t.real,t.localN,t.gateN,t.gateX,t.member,t.run⟩

end R5NewNumber
