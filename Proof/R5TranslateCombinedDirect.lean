import R5TranslateCombinedEval

/-! 仅对同一受检实现的剩余行要求真值。各分支可各自选择证明真值的方法。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateCombined.Eval
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open R5AdmissibleModel R5AdmissibleSemantics
open R5TranslatePool (entries)
open R5TranslateProgram (DiagramFor I)
open R5TranslateRows (ValidAt Inputs initial)
open R5UpperKB.Machine (implementation)
open R5UpperChecker (proofs)
open R5AdmissibleDomain (PerSeed)
open R5TranslateEval (P)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : R5UpperTruth.Frame L} {G : L.M} {K : F.Context G}
    {h d i b n : N L} {r T S q g : Obj V} {flag : Bool} {W : DiagramFor K R (entries L r) h d}
    {σ : Env L}

def Direct (K : F.Context G) {R : RawModel (E L)} {r : Obj V} {h d : N L}
    (W : DiagramFor K R (entries L r) h d) :=
  ∀ i n σ g, Pending K W i n σ g → TrueLine (inL V) F.c F.d F.t K.v n.val g

variable (a : Setup K R P h b r flag d W T S q)
include a

theorem Setup.direct_iff : Direct K W ↔ ValidAt K (Images K W) := by
  constructor
  · rintro u _ g ⟨n,i,σ,rfl,v⟩ _
    exact (a.dispatch (laws R) v).elim id (u i n σ g)
  intro u i n σ g v
  exact u _ _ ⟨n,i,σ,rfl,v.toSite⟩ (a.placed.decode.well v.image)

theorem Setup.of_requests (u : Requests K W) : Direct K W :=
  a.direct_iff.mpr (a.valid (laws R) u)

theorem Setup.reject_direct (u : Direct K W) :
    ¬∃ X, Mem (inL V) X F.B.D.val ∧ K.Describes X := by
  obtain ⟨f,e,w⟩ := K.has_end
  have x : Inputs K R h (Images K W) W.d S (I K W) (initial K) q :=
    ⟨a.placed.decode,a.placed.shifts,a.placed.expand _,R5TranslateCombined.axioms K W,
      a.placed.last.ordinary⟩
  exact R5TranslateRows.reject ((checked_head R h).mp a.head).1.1 x (a.direct_iff.mp u) e w
    (R5TranslateImp.bridge K R checked a.placed.edges a.placed.graphs a.placed.last e)
omit a

def Finish := ∀ {X : Type} [Nonempty X] {Y : Relation X} {M : Layer Y}
    [LinearOrder (N M)] [_root_.Zero (N M)] {s : RawModel (E M)}
    {H : R5UpperTruth.Frame M} {A : M.M} {J : H.Context A} {j z : N M} {a : Obj Y}
    {t : Bool} {k : N M} {Q : DiagramFor J s (entries M a) j k} {T S q : Obj Y},
    Setup J s P j z a t k Q T S q → Direct J Q

theorem of_residual (u : Residual) : Finish := fun a => a.of_requests (u a)

theorem heads_direct (u : Finish) : HeadSound checked := by
  intro X _ Y M _ j ok
  obtain ⟨ord,z,⟨s⟩⟩ := model M
  obtain ⟨H⟩ := R5UpperTruth.frame M
  obtain ⟨A,e,_,t⟩ := concrete s H ok s.zero
  obtain ⟨J⟩ := H.context A
  obtain ⟨K,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a⟩ := t J
  rintro ⟨_,m,path⟩
  exact a.reject_direct (u a) (K.trace_of_path m path (fun x y => (e x y).mpr))

theorem internal_direct (u : Finish) : R5AdmissibleRoot.Internal (implementation checked) :=
  R5UpperKB.internal _ (heads_direct u)

theorem theory_direct (u : Finish) : R5AdmissibleDomain.sizeS < Bare.pto Syntax.D₁Named :=
  R5AdmissibleRoot.theory_strict _ proofs (internal_direct u)

theorem upper_direct (u : Finish) (p : PerSeed) :
    R5AdmissibleDomain.B p.globalWO < Bare.pto R5UpperEnumeration.UNamed :=
  (p.bound.trans_lt (theory_direct u)).trans_le R5UpperEnumeration.monotone

end
end R5TranslateCombined.Eval
