import R5TranslateCombinedEvalSix

/-! 保留完全相同的合取头。按新燃料在同一模型中重建边图、槽与译图。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateCombined.Eval
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5AdmissibleSemantics
open R5TranslateImp R5TranslateEnd
open R5TranslateSymbols (ruleFor Compatible compatible oneFor totalFor supplyFor decodeFor)
open R5TranslatePool (entries)
open R5TranslateProgram (DiagramFor I filtered)
open R5TranslateNumber (Fuel Tags)
open R5UpperChecker (checker)
open R5TranslateFixed (Placed Spec Routing allocate catalogue_read program_read)
noncomputable section

def withFuel (C : Machine.Parts checker) : Machine.Parts checker := { program with fuel := C.fuel }
abbrev checked := withFuel R5TranslateEval.P

theorem standard_head (C : Machine.Parts checker) (p e : ℕ) :
    standard (indexOf (withFuel C).head.code) p e ↔ checker.verify p e :=
  R5TranslateCombined.standard_head p e

variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L)) (C : Machine.Parts checker)
    {h : N L}

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem accepted (h : N L) : Accepted L (withFuel C) h ↔ Accepted L program h := Iff.rfl

theorem records (h x y t : N L) : (Record L (withFuel C) h x y t ↔ Record L C h x y t) ∧
    (Machine.Cert R (withFuel C) h x y t ↔ Record L C h x y t) :=
  ⟨Iff.rfl,R5TranslateFixed.cert_iff R C x y t⟩

structure Setup (h b : N L) (r : Obj V) (flag : Bool) (d : N L)
    (Q : DiagramFor J R (entries L r) h d) (T S q : Obj V) : Prop where
  head : Accepted L (withFuel C) h
  placed : Placed J R C h b r flag d Q T S q
  routing : Routing J R C b r
  agreed : Compatible R J d (R.right (R.right h))

theorem place (sp : Spec R C) (ok : Accepted L (withFuel C) h) (eg : Edges (withFuel C) h G)
    (extra : N L) : ∃ K : F.Context G, Sub (inL V) J.v K.v ∧
      K.l=J.l ∧ K.r=J.r ∧ K.R=J.R ∧ (∀ i, i<8 → K.σ i=J.σ i) ∧ ∃ b r, extra < b ∧
      ∃ flag d, ∃ Q : DiagramFor K R (entries L r) h d, ∃ T S q, Setup K R C h b r flag d Q T S q := by
  have pass := (branches R ((accepted C h).mp ok)).1
  obtain ⟨check,sel,ts⟩ := (R5TranslateProgram.checks R h).mp pass
  obtain ⟨flag,d,m,code⟩ := split_head R check
  obtain ⟨W,s,σ,u₁,u₂,u₃,b,r,v,c,u,p⟩ := allocate J R C h extra
  obtain ⟨K,z,k₁,k₂,k₃,k₄,g,w⟩ := prepare (Fuel C) d (R.right (R.right h)) W
  have a := p.extend z
  obtain ⟨te,one,sup⟩ := a.rules
  have co := compatible R K (a:=Fuel C) (fun _ i => sp.agree i) w
  let A := entries L r
  obtain ⟨Q⟩ := R5TranslatePool.graph R (ruleFor K R A d (R.right (R.right h)))
  obtain ⟨T,rt⟩ := Q.project
  obtain ⟨q,cp⟩ := copy_of_code Q K check rt m code (supplyFor K R A _ _)
  have dec := decodeFor K R A one co Q rt
  obtain ⟨S,y,l,t⟩ := filtered K Q dec cp
  have tags : Tags R K (ruleFor K R A d (R.right (R.right h))) := by
    constructor
    · intro j
      cases j
      · exact catalogue_read co g 0
      exact catalogue_read co g 1
    exact catalogue_read co g 3
  refine ⟨K,fun _ j => z _ (s _ j),k₁.trans u₁,k₂.trans u₂,k₃.trans u₃,
    fun i m => (k₄ i m).trans (congrFun σ i),b,r,v,flag,d,Q,T,S,q,ok,⟨pass,eg,g,
    ⟨sp,u,c,?_,tags,dec,oneFor K R A one co,ts⟩,y,l,t,?_,?_⟩,a,co⟩
  · intro k h'
    exact program_read sp co g (fun _ => a.read h')
  · exact R5TranslateShifts.of_templates Q (R5TranslateShifts.rule_templates K co te) check.1
  exact fun _ => R5TranslateExpand.expand Q (totalFor K R A sup _ _) check.1
    (R5TranslateExpand.needed_selected R sel)

theorem actual (sp : Spec R C) (F : R5UpperTruth.Frame L) (ok : Accepted L (withFuel C) h)
    (extra : N L) : ∃ G : L.M, Edges (withFuel C) h G ∧ (∀ x y : N L,
      Graph.Entry (inL V) G.val x.val y.val ↔ ∃ t, Machine.Cert R (withFuel C) h x y t) ∧
    ∀ J : F.Context G, ∃ K : F.Context G, Sub (inL V) J.v K.v ∧
      K.l=J.l ∧ K.r=J.r ∧ K.R=J.R ∧ (∀ i, i<8 → K.σ i=J.σ i) ∧ ∃ b r, extra<b ∧
      ∃ flag d, ∃ Q : DiagramFor K R (entries L r) h d, ∃ T S q, Setup K R C h b r flag d Q T S q := by
  obtain ⟨G,eg⟩ := graph_record (withFuel C) L F h
  exact ⟨G,eg,fun x y => (eg x y).trans (exists_congr fun t => (records R C h x y t).2.symm),
    fun J => place J R C sp ok eg extra⟩

end
end R5TranslateCombined.Eval
