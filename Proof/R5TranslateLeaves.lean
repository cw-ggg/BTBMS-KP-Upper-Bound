import R5UpperTranslation
import R5TruthArithmetic
import R5TruthLogic
import R5TruthScheme
import R5TranslateLeavesOrigins

/-! 共用原证明带的 `LeafSound`，并把可读行落在同一层和同一前缀。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateLeaves
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperTranslation R5AdmissibleSemantics
open R5AdmissibleModel R5UpperKB
open R5UpperTruth (Frame Build)
open R5UpperChecker (pr_number pr_logic)
noncomputable section

def extra : Leaves := R5TruthArithmetic.join (fun L F n f =>
  R5TruthLogic.extra L F n f ∨ R5TruthScheme.extra L F n f)

theorem sound : LeafSound extra := by
  apply R5TruthArithmetic.joined
  intro X _ W A F G J n f e w
  exact e.elim (fun h => R5TruthLogic.leaf_sound A F G J n f h w)
    (fun h => R5TruthScheme.leaf_sound A F G J n f h w)

variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
  [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L)) {A : Frame L}
  {G : L.M} (J : A.Context G)

def TrueAt (f : Obj V) := extra L A J.n f ∧ Well (inL V) f J.n ∧
  TrueLine (inL V) A.c A.d A.t J.v J.n f ∧ Thin.Graph.Entry (inL V) A.t f J.v

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem true_at {f : Obj V} (e : extra L A J.n f) (w : Well (inL V) f J.n) : TrueAt J f := by
  have h := sound L A G J J.n f e w
  exact ⟨e,w,h,h J.v J.mv (fun _ m => m) ((fits_iff A.row J.mv).mpr J.len)⟩

def Realized (u : N L) := ∃ p f, Origin R u p ∧
    Build (inL V) J.n J.σ (R5TruthArithmetic.sealedLine p) f ∧ TrueAt J f

theorem read_origin {u p} (v : Origin R u p) : Realized R J u := by
  obtain ⟨f,k,e,w,_⟩ := R5TruthArithmetic.closed A J (base R v)
  exact ⟨p,f,v,k,true_at J (.inl e) w⟩

/-- 任何实际 `number` 行。只在确有未读出的内部参数或首个失效点时保留余项。 -/
theorem number_row {h i : N L} (ok : Accepted L D h) (atRow : i < R.S (top R h))
    (yes : Run R (leafTest pr_number) (slot R h i)) :
    Realized R J (slot R h i) ∨ OpenRaw R (slot R h i) ∨ OpenComp R (slot R h i) ∨
      ∃ b, First R b ∧ b ≤ slot R h i := by
  rcases accepted_number R ok atRow with eq|bad
  · have k := (((accepted L R _).mp ok).step R atRow).2.1.1
    rcases resolve R (layer_pair R) k (eq.mp yes) with ⟨p,t⟩|a|b
    · exact .inl (read_origin R J t)
    · exact .inr (.inl a)
    exact .inr (.inr (.inl b))
  exact .inr (.inr (.inr bad))

/-- 与原升型归纳句同码时，辅助项完全任意。另给出纯隶属归纳壳。 -/
theorem induction {u : N L} (e : R.left u = PAWord.ind.get R u) :
    Realized R J u ∧ ∃ f, R5TruthScheme.Number (inL V) J.n f (J.σ 0) (J.σ 1) ∧ TrueAt J f := by
  obtain ⟨f,k,w⟩ := R5TruthScheme.has_number J
  exact ⟨read_origin R J (p:=inductionOn lessIndex) ⟨e.trans (ind_code R u),.inr (.inl rfl)⟩,
    f,k,true_at J (.inr (.inr (.inr ⟨_,_,k⟩))) w⟩

def ReflAt (σ : N L → Obj V) (u : N L) (f : Obj V) :=
  R.left u = R.pair (num R 0) (R.pair (X R u) (X R u)) ∧
  R5TruthLogic.EqAt (inL V) J.n f (σ (X R u)) (σ (X R u))

theorem refl {u : N L} (σ : N L → Obj V) (mi : Mem (inL V) (σ (X R u)) J.n)
    (e : R.left u = R.pair (num R 0) (R.pair (X R u) (X R u))) :
    ∃ f, ReflAt R J σ u f ∧ TrueAt J f := by
  obtain ⟨p,t⟩ := kp_pair L.H.innerCore (σ (X R u)) (σ (X R u))
  obtain ⟨f,j⟩ := kp_node_exists L.H.innerCore J.n 0 p
  have a : R5TruthLogic.EqAt (inL V) J.n f (σ (X R u)) (σ (X R u)) := ⟨p,j,t⟩
  have v : R5TruthLogic.extra L A J.n f := .inr (.inl ⟨_,mi,a⟩)
  exact ⟨f,⟨e,a⟩,true_at J (.inr (.inl v)) (kp_well_atom L.H.innerCore J.fin (.inl j) t mi mi)⟩
end
end R5TranslateLeaves
