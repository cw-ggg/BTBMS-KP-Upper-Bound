import R5TranslateCombinedRows
import R5TranslateLow

/-! 对同一预算内副本，数值规格和低型查询可择一交付。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateCombined
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open R5AdmissibleModel R5AdmissibleSemantics
open R5TranslateSymbols (P)
open R5TranslatePool (entries)
open R5TranslateProgram (DiagramFor I)
open R5TranslateRows (ValidAt Axioms Read Inputs initial width)
open R5TranslateLow (CA CaData Clock ClockData Spine moved)
open R5TranslateVerified (Number Matrix Linked T)
open R5TranslateLeaves (Body Y)
open R5TranslateRec (matrixCode)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : R5UpperTruth.Frame L} {G : L.M} {K : F.Context G}
    {h d i b n : N L} {r T₀ S q f g : Obj V} {flag : Bool} {W : DiagramFor K R (entries L r) h d}
    {σ : Env L}

def Query (K : F.Context G) {R : RawModel (E L)} {A : R5TranslatePool.AtomRule (inL V)}
    (W : R5TranslatePool.Diagram R A) (u n : N L) (σ : Env L) :=
  let x := matrixCode R u
  let z := moved R true R.zero x
  (∃ k, CA R k x (R.left u) ∧ CaData K W k x n σ) ∨
    Clock R x (R.left u) ∧ (Spine R z → ClockData K W z n σ)

theorem query_true {A : R5TranslatePool.AtomRule (inL V)} {Q : R5TranslatePool.Diagram R A}
    {u : N L} (dec : R5TranslateRows.Decoder R Q.d T₀ Q.I) (tags : R5TranslateLow.Tags K Q)
    (v : I K Q (R.left u) n.val σ g) (z : Query K Q u n σ) :
    TrueLine (inL V) F.c F.d F.t K.v n.val g :=
  R5TranslateLow.valid dec tags _ _ ⟨n,_,_,σ,rfl,v,z⟩ (dec.well v.2)

def Comp (R : RawModel (E L)) (u : N L) := Matrix R (Y R u) (Body R u) ∧
  Linked R (T.eval R T.compSchema (R.right u)) (R.left u)

variable (a : Setup K R h b r flag d W T₀ S q f)
include a

theorem Setup.no_comp (v : Pending K W i n σ g) : ¬Comp R (slot R h i) := by
  rintro ⟨m,l⟩
  exact v.cert (.comp m (matrix a.placed v.pos m) l)

theorem Setup.low_true (u : Site K W i n σ g) (p : Query K W (slot R h i) n σ) :
    TrueLine (inL V) F.c F.d F.t K.v n.val g := by
  have t := a.placed.terminal.original
  exact query_true t.decoder (R5TranslateLow.tags t.agreed _ W) u.image p

omit a

/-- 保留实际受检行的附查。低型行可与数值行重叠，重叠只需其中一方。 -/
def Requests (K : F.Context G) {R : RawModel (E L)} {r : Obj V} {h d : N L}
    (W : DiagramFor K R (entries L r) h d) :=
  ∀ i n σ g, Pending K W i n σ g → ¬Comp R (slot R h i) →
    (Number R (slot R h i) ∨ R5TranslateSorts.Other R (slot R h i) ∧ Low R (slot R h i)) →
    (Number R (slot R h i) ∧ Numeric R P (slot R h i)) ∨ Query K W (slot R h i) n σ

include a

theorem Setup.valid (u : Requests K W) : ValidAt K (Images K W) := by
  apply a.valid_iff.mpr
  intro i n σ g v
  rcases u i n σ g v (a.no_comp v) (a.classify v) with ⟨y,z⟩|p
  · exact (a.close_number v y z).elim
  exact a.low_true v.toSite p

theorem Setup.axioms (u : Requests K W) :
    Axioms R h (Limit K R h) (I K W) (fun m g => K.Leaf m g ∨ Images K W m g) ∧
    ValidAt K (Images K W) := ⟨R5TranslateCombined.axioms K W,a.valid u⟩

theorem Setup.row_true (u : Requests K W) (v : Site K W i n σ g) :
    Read R W.d T₀ (stmt R h i) n g ∧ Read R W.d S (stmt R h i) n g ∧ Well (inL V) g n.val ∧
      TrueLine (inL V) F.c F.d F.t K.v n.val g := by
  have t := a.placed.terminal
  have wf := t.decode.well v.image
  exact ⟨(t.original.decoder.read _ _ _).mpr ⟨σ,v.image.2⟩,(t.decode.read _ _ _).mpr ⟨σ,v.image⟩,
    wf,a.valid u _ _ ⟨n,i,σ,rfl,v⟩ wf⟩

theorem Setup.inputs (u : Requests K W) :
    Inputs K R h (Images K W) W.d S (I K W) (initial K) q ∧ ValidAt K (Images K W) ∧
      K.End f ∧ Well (inL V) f K.n ∧ R5TranslateRows.Local K (width K R).val q f := by
  have t := a.placed.terminal
  have c := a.axioms u
  exact ⟨⟨t.decode,a.placed.shifts,a.placed.expand _,c.1,t.last.ordinary⟩,c.2,
    t.original.final,t.original.wf,t.original.localTruth⟩

theorem Setup.reject (u : Requests K W) : ¬∃ X, Mem (inL V) X F.B.D.val ∧ K.Describes X := by
  obtain ⟨x,y,z,v,w⟩ := a.inputs u
  exact R5TranslateRows.reject ((checks R h).mp a.head).1.1 x y z v w
end
end R5TranslateCombined
