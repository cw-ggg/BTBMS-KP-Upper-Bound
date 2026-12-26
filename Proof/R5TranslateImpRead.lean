import R5TranslateImpAtom

/-! 逐节点读取实际满足表。外部归纳只用于固定的带标记末式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5TranslateImp
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second BoundedDef Parse Truth Formula Function
open R5AdmissibleModel R5AdmissibleSemantics R5UpperKB R5UpperTranslation R5TranslateEnd
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
  {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
  [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
  {n m f v : Obj V} {σ : Env L} {u : ℕ → N L → N L → Prop}

abbrev positions (σ : Env L) (i : ℕ) := σ false (num R i)

theorem position_push (σ : Env L) (i : ℕ) (n : Obj V) :
    positions R (push σ false (num R i) n) = update (positions R σ) i n := by
  funext j
  by_cases a : j=i <;> simp [positions,push,(digits R).eq_iff,a]

theorem read (graphs : Graphs J u) {p : Formula} (tree : RenderAt R (Atom J) p n σ f)
    (mv : Mem (inL V) v F.d) (sub : Sub (inL V) J.v v) (len : Graph.OnDomain (inL V) v n)
    {ρ : ℕ → F.C} (fit : Truth.Match (inL V) F.c v (positions R σ) ρ) :
    Well (inL V) f n ∧ (Graph.Entry (inL V) F.t f v ↔
      p.Real (onC F u) (fun _ => True) ρ (fun _ _ => False)) := by
  let H := L.H.innerCore
  induction p generalizing n σ f v ρ with
  | mem | exSet => exact False.elim tree
  | eq i j =>
    obtain ⟨_,e,a⟩ := tree
    obtain ⟨_,fn,l,_⟩ := (F.row.1.1 _).mp mv
    obtain rfl := H.same_length len l
    have wf := kp_well_atom H fn (.inl e) a (len.domain (fit i)) (len.domain (fit j))
    exact ⟨wf,(node_iff H F.row e wf mv ((fits_iff F.row mv).mpr len)).trans
      ((Truth.atom_iff false a len (fit i) (fit j)).trans Subtype.val_inj)⟩
  | rel k i j => exact atom_iff J graphs (k:=k) tree mv sub len (fit i) (fit j)
  | neg p ih =>
    obtain ⟨_,e,h⟩ := tree
    obtain ⟨w,a⟩ := ih h mv sub len fit
    have wf := kp_well_not H w.root.1 e w
    exact ⟨wf,(node_iff H F.row e wf mv ((fits_iff F.row mv).mpr len)).trans (not_congr a)⟩
  | and p q ih jh =>
    obtain ⟨_,_,_,e,pair,h,k⟩ := tree
    obtain ⟨w,a⟩ := ih h mv sub len fit
    obtain ⟨z,b⟩ := jh k mv sub len fit
    have wf := kp_well_and H w.root.1 e pair w z
    exact ⟨wf,(node_iff H F.row e wf mv ((fits_iff F.row mv).mpr len)).trans
      ((conj_iff pair).trans (and_congr a b))⟩
  | ex i p ih =>
    obtain ⟨m,g,e,s,h⟩ := tree
    have step (x : F.C) {b : Obj V} (mb : Mem (inL V) b F.d) (ap : Val.Append (inL V) v x.val b) :=
      ih h mb (fun _ r => app_sub ap _ (sub _ r)) (kp_push_length H F.row mb len s ap)
        (ρ:=update ρ i x) (by rw [position_push]; exact fit.kp_next H i x len ap)
    obtain ⟨_,fn,l,_⟩ := (F.row.1.1 _).mp mv
    obtain rfl := H.same_length len l
    obtain ⟨_,mb,ap⟩ := F.row.1.2.2 _ mv _ (ρ i).property
    have wf := kp_well_ex H fn e s (step (ρ i) mb ap).1
    refine ⟨wf,(node_iff H F.row e wf mv ((fits_iff F.row mv).mpr len)).trans ?_⟩
    change SomeValue (inL V) F.c F.d F.t g v ↔ ∃ x : F.C,
      p.Real (onC F u) (fun _ => True) (update ρ i x) (fun _ _ => False)
    constructor
    · rintro ⟨x,b,mx,m,a,t⟩
      exact ⟨⟨x,mx⟩,(step ⟨x,mx⟩ m a).2.mp t⟩
    rintro ⟨x,t⟩
    obtain ⟨b,m,a⟩ := F.row.1.2.2 _ mv _ x.property
    exact ⟨_,b,x.property,m,a,(step x m a).2.mpr t⟩

end
end R5TranslateImp
