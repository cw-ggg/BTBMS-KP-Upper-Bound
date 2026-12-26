import R5TranslateImpRead

/-! 只在真实存在的追加行取实例。前缀本身无需任何数值槽。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateImp
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second BoundedDef Parse Truth Formula
open GapStudy.ThreeSort.Arithmetic
open R5AdmissibleModel R5AdmissibleSemantics R5UpperKB R5UpperTranslation R5TranslateEnd
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
  {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
  [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
  {q f pool T : Obj V} {u : ℕ → N L → N L → Prop} {h d : N L} {b : Bool} {I : Image L}

theorem appended (graphs : Graphs J u)
    (tree : RenderAt R (Atom J) (liftFormula (template b)) (size R J).val (initial J) q)
    {z : F.C} {w : Obj V} (mw : Mem (inL V) w F.d) (ap : Val.Append (inL V) J.v z.val w) :
    Well (inL V) q (size R J).val ∧ (Graph.Entry (inL V) F.t q w ↔
      (liftFormula (template b)).Real (onC F u) (fun _ => True) (fun _ => z) (fun _ _ => False)) :=
  read J R graphs tree mw (app_sub ap) (kp_push_length L.H.innerCore F.row mw J.len (successor R J) ap)
    (ρ:=fun _ => z) (fun _ => (ap.kp_entry L.H.innerCore J.len).mpr (.inr ⟨rfl,rfl⟩))

def Witness (q f : Obj V) := ∃ z : F.C, Common F z.val ∧ ∃ w, Mem (inL V) w F.d ∧
    Val.Append (inL V) J.v z.val w ∧ (Graph.Entry (inL V) F.t q w ↔ Graph.Entry (inL V) F.t f J.v)

theorem witness (edges : ReadsEdges h G) (graphs : Graphs J (dict d (R.right (R.right h))))
    (c : Copy R J h pool T I (Atom J) b d q) (e : J.End f) : Witness J q f := by
  obtain ⟨z,t⟩ := commonC F
  obtain ⟨w,m,a⟩ := F.row.1.2.2 _ J.mv _ z.property
  exact ⟨z,t,w,m,a,(appended J R graphs c.tree m a).2.trans (guard_end F R J edges c.domain e t)⟩

end
end R5TranslateImp
