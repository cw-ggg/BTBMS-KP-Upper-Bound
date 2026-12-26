import R5TranslateCombinedEvalMatrix

/-! Sorts.read 只用目录的 0–4、7–9 号，故其证明对任意新图的燃料参数通用。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateCombined.Eval
open R5TranslateSorts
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

theorem locate (clock : ℕ) (d e : N L) {k : ℕ} (s : Known k) :
    ∃ j, num R k = env R d e j ∧ actualRel F k = onC F (tests clock d e) j := by
  cases s with
  | small h =>
    refine ⟨k,(if_pos h).symm,?_⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | _+5 => omega
  | @large k h =>
    rw [Nat.add_comm]
    rcases h with rfl|rfl|rfl
    · exact ⟨7,rfl,rfl⟩
    · exact ⟨8,rfl,rfl⟩
    exact ⟨9,rfl,rfl⟩

variable {clock : ℕ} (D : Decoder R Q.d T Q.I) (c : Compatible R J d e) (g : Graphs J (tests clock d e))
    {n : N L} {σ : Env L} {f v : Obj V} {ρ : ℕ → F.C}
include D c g

theorem safe_value {p : Formula} (s : Safe p) (i : Q.I (code R p) n.val σ f)
    (mv : Mem (inL V) v F.d) (sub : Sub (inL V) J.v v) (len : Graph.OnDomain (inL V) v n.val)
    (fit : Truth.Match (inL V) F.c v (positions R σ) ρ) :
    Graph.Entry (inL V) F.t f v ↔ p.Real (actualRel F) (fun _ => True) ρ (fun _ _ => False) := by
  let H := L.H.innerCore
  induction p generalizing n σ f v ρ with
  | mem | exSet => exact False.elim s
  | eq x y =>
    obtain ⟨_,b,r⟩ := Q.layout.atom false i (R.left_pair _ _)
    simp only [code,encode,R.left_pair,R.right_pair] at r
    exact (node_iff H F.row b (D.well i) mv ((fits_iff F.row mv).mpr len)).trans
      ((Truth.atom_iff false r len (fit x) (fit y)).trans Subtype.val_inj)
  | rel k x y =>
    obtain ⟨j,b,r⟩ := locate clock (R:=R) (F:=F) d e (k:=k) s
    obtain ⟨_,_,_,z,w⟩ := i
    have t := Q.rel z w (R.left_pair _ _)
    simp only [code,encode,R.left_pair,R.right_pair,b] at t
    rw [Real,r]
    exact (R5TranslateImp.atom_iff J g (recover_atom J R A c t) mv sub len (fit x) (fit y)).2
  | neg p ih =>
    obtain ⟨_,b,j⟩ := D.neg i
    exact (node_iff H F.row b (D.well i) mv ((fits_iff F.row mv).mpr len)).trans
      (not_congr (ih s j mv sub len fit))
  | and p q ih jh =>
    obtain ⟨_,_,_,b,pair,j,k⟩ := D.and i
    exact (node_iff H F.row b (D.well i) mv ((fits_iff F.row mv).mpr len)).trans
      ((conj_iff pair).trans (and_congr (ih s.1 j mv sub len fit) (jh s.2 k mv sub len fit)))
  | ex x p ih =>
    obtain ⟨a,b,j⟩ := D.bind false i
    have step (y : F.C) {u : Obj V} (m : Mem (inL V) u F.d) (ap : Val.Append (inL V) v y.val u) :=
      ih s j m (fun _ t => app_sub ap _ (sub _ t))
        (kp_push_length H F.row m len (R5TranslateRows.succ R n) ap)
        (ρ:=update ρ x y) (by rw [position_push]; exact fit.kp_next H x y len ap)
    refine (node_iff H F.row b (D.well i) mv ((fits_iff F.row mv).mpr len)).trans ?_
    change SomeValue (inL V) F.c F.d F.t a v ↔ ∃ y : F.C,
      p.Real (actualRel F) (fun _ => True) (update ρ x y) (fun _ _ => False)
    constructor
    · rintro ⟨y,u,my,m,ap,t⟩
      exact ⟨⟨y,my⟩,(step ⟨y,my⟩ m ap).mp t⟩
    rintro ⟨y,t⟩
    obtain ⟨u,m,ap⟩ := F.row.1.2.2 _ mv _ y.property
    exact ⟨_,u,y.property,m,ap,(step y m ap).mpr t⟩

open GapStudy.ThreeSort
open R5AdmissibleDomain (realOrder)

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
  rw [R5TranslateSorts.comparison,real_imp] at w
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

theorem six_true {p : N L} (s : Six R p) (u : Q.I p n.val σ f) :
    TrueLine (inL V) F.c F.d F.t J.v n.val f := by
  obtain ⟨p,z,rfl⟩ := s
  rw [←original_code R] at u
  rcases z with a|rfl
  · exact shape_line D c g a u
  exact order_line D c g u

end
end R5TranslateCombined.Eval
