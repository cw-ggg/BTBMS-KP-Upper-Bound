import R5TranslateSortsKnown

/-! 在同一 Q.I、任意内部双槽图和前缀扩张赋值上逐层读回。 -/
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

abbrev code {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop}
    (r : RawModel W) (p : Formula) := R5TranslateEnd.encode r (num r) p

theorem locate (d e : N L) {k : ℕ} (s : Known k) :
    ∃ j, num R k = env R d e j ∧ actualRel F k = onC F (tests fuel d e) j := by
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

variable (D : Decoder R Q.d T Q.I) (c : Compatible R J d e) (g : Graphs J (tests fuel d e))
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
    obtain ⟨j,b,r⟩ := locate (R:=R) (F:=F) d e (k:=k) s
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

omit D c g in
theorem assignment {p : N L} (i : Q.I p n.val σ f) (mv : Mem (inL V) v F.d)
    (len : Graph.OnDomain (inL V) v n.val) :
    ∃ ρ, Truth.Match (inL V) F.c v (positions R σ) ρ := by
  obtain ⟨_,_,_,a,_⟩ := i
  obtain ⟨_,_,_,r⟩ := (F.row.1.1 _).mp mv
  have h (k : ℕ) : ∃ x : F.C, Graph.Entry (inL V) v (positions R σ k) x.val := by
    obtain ⟨x,t,_⟩ := len.2 _ (a.fst.slot (num R k))
    exact ⟨⟨x,r _ _ t⟩,t⟩
  exact ⟨fun k => (h k).choose,fun k => (h k).choose_spec⟩
end
end R5TranslateSorts
