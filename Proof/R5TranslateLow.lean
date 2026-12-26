import R5TranslateLowRows
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateLow
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
open R5UpperTruth (Frame MemAt EqualTruth Both memAt_iff)
open R5TranslatePool (Diagram AtomRule Maps)
open R5TranslateRows (Decoder succ)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : Frame L} {G : L.M} {J : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q x y d w n : N L} {f g v : Obj V} {σ : Env L}
open R5TranslateProgram (DiagramFor Terminal LeavesAt)
open R5TranslateSymbols (P)
open R5TranslateRows (cap ValidAt)
open R5UpperChecker (checker)
open R5TranslateImp (Edges)
variable {h : N L} {b : Bool} {S t : Obj V}

theorem combined (R : RawModel (E L)) (C : Machine.Parts checker) (h : N L) :
    (∀ i j, standard (indexOf (meet B C).head.code) i j ↔ checker.verify i j) ∧
    (Accepted L (meet B C) h ↔ (Accepted L P h ∧ Tests R h) ∧ Accepted L C h) ∧
    ∀ x y t, Machine.Cert R (meet B C) h x y t ↔ Record L P h x y t := by
  refine ⟨?_,(accepted_meet B C L h).trans (and_congr_left' (checked_head R h)),
    fun _ _ _ => R5TranslateSymbols.cert_iff R _ _ _⟩
  intro i j
  rw [Machine.std_test,R5AdmissibleRoot.accepts,Nat.unpair_pair]

theorem reject {W : DiagramFor J R A h d} (ok : Accepted L B h)
    (z : Terminal J R A h b d W Y S f t)
    (sh : R5TranslateRows.Shifts R h (I J W))
    (ex : R5TranslateRows.Expand R h (R5TranslateRows.cap R h (R5TranslateRows.width J R)) (I J W))
    (m : Matrices J W h (R5TranslateRows.cap R h (R5TranslateRows.width J R)))
    {a : Obj V → Obj V → Prop} (o : Other J W h (R5TranslateRows.cap R h (R5TranslateRows.width J R)) a)
    (v : ValidAt J a) : ¬∃ X, Mem (inL V) X F.B.D.val ∧ J.Describes X :=
  z.reject ⟨sh,ex,(reduce ok z m).mpr ⟨_,o,v⟩⟩

theorem actual (R : RawModel (E L)) (F : Frame L) (ok : Accepted L B h) :
    ∃ G : L.M, Edges P h G ∧ (∀ x y : N L, Graph.Entry (inL V) G.val x.val y.val ↔
      ∃ t, Machine.Cert R B h x y t) ∧
      ∃ K : F.Context G, ∃ b d, ∀ D : AtomRule (inL V), R5TranslatePool.Single D →
      R5TranslatePool.Supplies D K.n L → ∃ W : DiagramFor K R D h d, ∃ T S q f,
        Terminal K R D h b d W T S q f ∧ Tests R h ∧ ValidAt K (Lines K W) ∧
        (Matrices K W h (R5TranslateRows.cap R h (R5TranslateRows.width K R)) →
          (LeavesAt K W h ↔ ∃ a, Other K W h (R5TranslateRows.cap R h (R5TranslateRows.width K R)) a ∧ ValidAt K a)) := by
  obtain ⟨p,st⟩ := (checked_head R h).mp ok
  obtain ⟨G,edge⟩ := graph_record P L F h
  obtain ⟨J⟩ := F.context G
  obtain ⟨K,_,_,_,_,_,b,d,_,_,_,_,_,make⟩ := R5TranslateProgram.terminal J R p edge
  refine ⟨G,edge,fun x y => (edge x y).trans (exists_congr fun t =>
    (R5TranslateSymbols.cert_iff R x y t).symm),K,b,d,?_⟩
  intro D one all
  obtain ⟨W,T,S,q,f,z⟩ := make D one all
  exact ⟨W,T,S,q,f,z,st,valid z.original.decoder (tags z.original.agreed D W),reduce ok z⟩
end
end R5TranslateLow
