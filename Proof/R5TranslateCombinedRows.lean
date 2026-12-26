import R5TranslateCombinedNumber

/-! 仅察看预算内的实际译本。每一原行都从同一前缀取逻辑、分型和数值证书。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateCombined
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open R5AdmissibleModel R5AdmissibleSemantics
open R5TranslateSymbols (P ruleFor)
open R5TranslatePool (entries)
open R5TranslateProgram (DiagramFor I Data)
open R5TranslateAtoms (Placed)
open R5TranslateRows (ValidAt Axioms width budget rank Read)
open R5TranslateNumber (Certificate)
open R5TranslateLogic (Uniform)
open R5TranslateShifts (Templates)
open R5TranslateSorts (Six)
open R5TranslateVerified (Number)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : R5UpperTruth.Frame L} {G : L.M} {K : F.Context G}
    {h d i b n : N L} {r T S q f g : Obj V} {flag : Bool} {W : DiagramFor K R (entries L r) h d}
    {σ : Env L}

structure Setup (K : F.Context G) (R : RawModel (E L)) (h b : N L) (r : Obj V) (flag : Bool)
    (d : N L) (W : DiagramFor K R (entries L r) h d) (T S q f : Obj V) : Prop where
  head : Accepted L program h
  placed : Placed K R h b r flag d W T S q f

variable (a : Setup K R h b r flag d W T S q f)
include a

theorem Setup.data : Data K R program h flag d := by
  have v := a.placed.data
  exact ⟨v.scene,a.head,v.base,v.edges,v.normalized,v.domain,v.code,v.graphs,v.shared⟩

theorem Setup.uniform : Uniform L (entries L r) K.n :=
  R5TranslateLogic.entries_uniform a.placed.routing.inside a.placed.routing.one

theorem Setup.rules :
    let A := ruleFor K R (entries L r) d (R.right (R.right h))
    Uniform L A K.n ∧ Templates A K.n ∧ R5TranslatePool.Single A ∧ R5TranslatePool.Supplies A K.n L := by
  have z := a.placed.terminal.original
  exact ⟨R5TranslateLogic.uniform z.agreed a.uniform,
    R5TranslateShifts.rule_templates K z.agreed a.placed.template,z.one,z.all⟩

theorem Setup.logic : R5TranslateLogic.Covers K R h W T S :=
  R5TranslateLogic.covers ((joint h).mp a.head).1 a.placed.terminal a.uniform

theorem Setup.six : R5TranslateSorts.Copies K W h S := R5TranslateSorts.copies a.placed.terminal

theorem Setup.at_number (c : Certificate K W P (slot R h i)) (j : I K W (stmt R h i) n.val σ g) :
    TrueLine (inL V) F.c F.d F.t K.v n.val g :=
  R5TranslateNumber.sound a.placed.terminal.original.decoder
    (R5TranslateNumber.tags _ a.data.graphs a.data.shared R) c j.2

omit a

def Limit (K : F.Context G) (R : RawModel (E L)) (h : N L) := R5TranslateRows.cap R h (width K R)

structure Site (K : F.Context G) {R : RawModel (E L)} {r : Obj V} {h d : N L}
    (W : DiagramFor K R (entries L r) h d) (i n : N L) (σ : Env L) (g : Obj V) : Prop where
  pos : i < R.S (top R h)
  leaf : Leaf R (slot R h i)
  bound : budget R (Limit K R h) (rank R i 2) n
  image : I K W (stmt R h i) n.val σ g

structure Pending (K : F.Context G) {R : RawModel (E L)} {r : Obj V} {h d : N L}
    (W : DiagramFor K R (entries L r) h d) (i n : N L) (σ : Env L) (g : Obj V) : Prop
    extends Site K W i n σ g where
  raw : Line R h i (slot R h i)
  logic : ¬R5TranslateLogic.Logic R (slot R h i)
  six : ¬Six R (stmt R h i)
  cert : ¬Certificate K W P (slot R h i)
  prop : ¬PropAx (inL V) n.val g
  known : ¬K.Leaf n.val g
  logical : ¬R5TruthLogic.Logical (inL V) n.val g

include a

theorem Setup.dispatch (v : Site K W i n σ g) :
    TrueLine (inL V) F.c F.d F.t K.v n.val g ∨ Pending K W i n σ g := by
  have wf := a.placed.terminal.decode.well v.image
  have row := line a.head v.pos
  by_cases p : PropAx (inL V) n.val g
  · letI : Nonempty (Obj V) := ⟨K.v⟩
    exact .inl (prop_valid L.H.innerCore F.row p)
  by_cases l : K.Leaf n.val g
  · exact .inl (K.leaf l wf)
  by_cases t : R5TruthLogic.Logical (inL V) n.val g
  · exact .inl (R5TranslateLogic.valid K _ _ t wf)
  by_cases s : Six R (stmt R h i)
  · exact .inl (R5TranslateSorts.direct R K W a.placed.single a.data.shared a.data.graphs _ _
      ⟨n,_,σ,rfl,s,v.image⟩ wf)
  by_cases c : Certificate K W P (slot R h i)
  · exact .inl (a.at_number c v.image)
  exact .inr ⟨v,row,fun e => t (a.logic i v.pos (row.logic.mpr e) n σ g v.image).1,s,c,p,l,t⟩

theorem Setup.close_number (v : Pending K W i n σ g) (y : Number R (slot R h i))
    (z : Numeric R P (slot R h i)) : False :=
  v.cert (z.certificate (z.local_data a.placed v.pos) a.placed y)

theorem Setup.classify (v : Pending K W i n σ g) : Number R (slot R h i) ∨
    R5TranslateSorts.Other R (slot R h i) ∧ Low R (slot R h i) :=
  ((((split a.head v.pos).mp v.leaf).resolve_left v.logic).resolve_left v.six)

omit a

def Images (K : F.Context G) {R : RawModel (E L)} {r : Obj V} {h d : N L}
    (W : DiagramFor K R (entries L r) h d) (m g : Obj V) :=
  ∃ n : N L, ∃ i σ, n.val=m ∧ Site K W i n σ g

theorem axioms (K : F.Context G) (W : DiagramFor K R (entries L r) h d) :
    Axioms R h (Limit K R h) (I K W) (fun m g => K.Leaf m g ∨ Images K W m g) :=
  fun i pos l n σ _ B u => .inr (.inr ⟨n,i,σ,rfl,pos,l,B,u⟩)

include a in
theorem Setup.valid_iff : ValidAt K (Images K W) ↔ ∀ i n σ g, Pending K W i n σ g →
    TrueLine (inL V) F.c F.d F.t K.v n.val g := by
  constructor
  · intro v i n σ g p
    exact v _ _ ⟨n,i,σ,rfl,p.toSite⟩ (a.placed.terminal.decode.well p.image)
  rintro u _ g ⟨n,i,σ,rfl,x⟩ _
  exact (a.dispatch x).elim id (u i n σ g)

theorem actual (R : RawModel (E L)) (F : R5UpperTruth.Frame L) (ok : Accepted L program h)
    (extra : N L) : ∃ G : L.M, R5TranslateImp.Edges program h G ∧
    (∀ x y : N L, Graph.Entry (inL V) G.val x.val y.val ↔ ∃t, Machine.Cert R program h x y t) ∧
    ∀ J : F.Context G, ∃ K : F.Context G, Sub (inL V) J.v K.v ∧ K.l=J.l ∧ K.r=J.r ∧ K.R=J.R ∧
      (∀ i, i<8 → K.σ i=J.σ i) ∧ ∃ b r, extra<b ∧ ∃ flag d,
      ∃ W : DiagramFor K R (entries L r) h d, ∃ T S q f, Setup K R h b r flag d W T S q f := by
  obtain ⟨G,e,c,t⟩ := R5TranslateAtoms.actual R F (branches R ok).1 extra
  refine ⟨G,e,c,?_⟩
  intro J
  obtain ⟨K,u,l,p,z,w,b,r,m,x,d,W,T,S,q,f,a⟩ := t J
  exact ⟨K,u,l,p,z,w,b,r,m,x,d,W,T,S,q,f,ok,a⟩
end
end R5TranslateCombined
