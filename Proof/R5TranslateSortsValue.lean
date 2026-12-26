import R5TranslateSortsRead

/-! 只用真实守卫的第二项。第一项仅作为良构子式保留。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateSorts
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5UpperTranslation R5UpperKB R5AdmissibleModel R5AdmissibleSemantics
open R5TranslateEnd R5TranslateSymbols R5TranslateImp R5TranslatePool
open R5TranslateRows (Decoder)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] {R : RawModel (E L)} {F : R5UpperTruth.Frame L} {G : L.M}
    {J : F.Context G} {A : AtomRule (inL V)} {d e : N L}
    {Q : Diagram R (ruleFor J R A d e)} {T : Obj V}

variable (D : Decoder R Q.d T Q.I) (c : Compatible R J d e) (g : Graphs J (tests fuel d e))
    {n : N L} {σ : Env L} {f v : Obj V} {ρ : ℕ → F.C}
open GapStudy.ThreeSort
open R5AdmissibleDomain (realOrder)
open R5TranslateRows (ValidAt)

/-- 旧式与较强式的唯一差异在于第一个守卫原子。 -/
def prefixG := Tagged.guards (Tagged.freeSlots (Tagged.depth realOrder)) (Tagged.width realOrder)
def coreG := Tagged.code conclusion (Tagged.freeSlots (Tagged.depth realOrder))
def guardG (k x y : ℕ) := Tagged.lowCode (.rel k x y) (Tagged.freeSlots (Tagged.depth realOrder))

theorem decompose : Tagged.statement realOrder =
    .imp prefixG (.imp (.and (guardG Raw.zeroIndex 0 0) (guardG Raw.succIndex 0 1)) coreG) := rfl

theorem comparison : Tagged.statement weaker = .imp prefixG (.imp
    (.and (.eq ((Tagged.freeSlots (Tagged.depth realOrder)).n 0)
      ((Tagged.freeSlots (Tagged.depth realOrder)).n 0)) (guardG Raw.succIndex 0 1)) coreG) := rfl

include D c g

theorem shape_line {p : Formula} (s : R5UpperChecker.shape p) (i : Q.I (code R p) n.val σ f) :
    TrueLine (inL V) F.c F.d F.t J.v n.val f := by
  intro v mv sub a
  have l := (fits_iff F.row mv).mp a
  obtain ⟨ρ,u⟩ := assignment i mv l
  exact (safe_value D c g (safe_shape s) i mv sub l u).mpr
    (shape_true F p s ρ _ (fun _ => trivial))

theorem order_line (i : Q.I (code R (Tagged.statement realOrder)) n.val σ f) :
    TrueLine (inL V) F.c F.d F.t J.v n.val f := by
  intro v mv sub a
  have l := (fits_iff F.row mv).mp a
  obtain ⟨ρ,u⟩ := assignment i mv l
  have w := order_true F R ρ (fun _ _ => False) (fun _ => trivial)
  rw [comparison,real_imp] at w
  rw [decompose] at i
  obtain ⟨b,k,ib,ik,im⟩ := D.imp i
  obtain ⟨t,z,it,iz,im'⟩ := D.imp ik
  obtain ⟨_,_,_,node,pair,_,iy⟩ := D.and it
  refine (imp_iff L.H.innerCore F.row im (D.well ib) (D.well ik) mv a).mpr fun hb =>
    (imp_iff L.H.innerCore F.row im' (D.well it) (D.well iz) mv a).mpr fun ht => ?_
  have hy := ((conj_iff pair).mp ((node_iff L.H.innerCore F.row node (D.well it) mv a).mp ht)).2
  have hw := w ((safe_value D c g (p:=prefixG) (safe_guards _ _) ib mv sub l u).mp hb)
  rw [real_imp] at hw
  have s : Safe (guardG Raw.succIndex 0 1) := Known.large (.inr (.inr rfl))
  exact (safe_value D c g (p:=coreG) (safe_code safe_conclusion _) iz mv sub l u).mpr
    (hw ⟨rfl,(safe_value D c g s iy mv sub l u).mp hy⟩)

end
end R5TranslateSorts
