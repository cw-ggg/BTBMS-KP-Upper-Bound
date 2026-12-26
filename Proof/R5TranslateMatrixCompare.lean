import R5TranslateMatrixView
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5TranslateMatrix
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslateVerified
open R5TranslatePool (AtomRule Diagram Maps Bundle recover small)
open R5TranslateNumber (State Call Room Tracks Reads Tags Form MatrixRead)
open Raw (PR PRPred)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)

variable {R J} {D : AtomRule (inL V)} (Q : Diagram R D) (T : Tables R)
    {k z z' n i y b l e : N L} {σ ρ τ : Env L} {A B v f u w g : Obj V}

def Agree (F : R5UpperTruth.Frame L) (s : Bool) (z A v z' B w i : Obj V) :=
  ∀ x, Mem (inL V) x F.c → ∀ y, Mem (inL V) y F.c →
  Value Q T s z A v i x → Value Q T s z' B w i y → x=y

def Compare (J : F.Context G) (y k : Obj V) :=
  ∀ z, Mem (inL V) z L.H.natural → ∀ A, Mem (inL V) A L.c →
  ∀ v, Mem (inL V) v F.d → ∀ f, Mem (inL V) f Q.d → View Q T J k z A v f →
  ∀ z', Mem (inL V) z' L.H.natural → ∀ B, Mem (inL V) B L.c →
  ∀ w, Mem (inL V) w F.d → ∀ g, Mem (inL V) g Q.d → View Q T J k z' B w g →
  (∀ i, Mem (inL V) i L.H.natural → Agree Q T F false z A v z' B w i ∧
    (i ≠ y → Agree Q T F true z A v z' B w i)) →
  (Graph.Entry (inL V) F.t f v ↔ Graph.Entry (inL V) F.t g w)

theorem bounded (J : F.Context G) (y : N L) : Def (inL V) {id} (Compare Q T J y.val) := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  unfold Compare View Agree Value GapStudy.Separation.Sub R5AdmissibleSemantics.Fits
  apply dAll
  kp_form

def Stable (J : F.Context G) (y k : N L) :=
  ∃ a, Reads J Q k a ∧ ∀ ρ τ, Form.Same y ρ τ → (a ρ ↔ a τ)

theorem Live.eval {a : Env L → Prop} (r : Reads J Q k a) (m : Live Q J k z A v f ρ)
    (h : ∀ s i, i < bound R z → ρ s i = τ s i) : Graph.Entry (inL V) F.t f v ↔ a τ := by
  obtain ⟨rfl,_,_,_,t,p,d,i⟩ := m
  exact r { t with track := fun s j l => (h s j l) ▸ t.track s j l } ⟨d,_,_,p,i⟩

theorem Live.inside (m : Live Q J k z A v f ρ) (s : Bool) (l : i < bound R z) :
    Mem (inL V) (ρ s i) F.c := by
  obtain ⟨_,_,_,_,t,_⟩ := m
  exact R5TranslateAtoms.inside t.mv t.len (t.track s _ l)

theorem stable_compare (a : Stable Q J y k) : Compare Q T J y.val k.val := by
  obtain ⟨a,r,e⟩ := a
  intro j mj A _ v _ f _ d j' mj' B _ w _ g _ d' h
  let z : N L := ⟨j,mj⟩
  let z' : N L := ⟨j',mj'⟩
  obtain ⟨ρ,p⟩ := (view_iff Q T (z:=z)).mp d
  obtain ⟨τ,q⟩ := (view_iff Q T (z:=z')).mp d'
  let α : Env L := fun s i => if i < bound R z then ρ s i else τ s i
  let β : Env L := fun s i => if i < bound R z' then τ s i else α s i
  have same (s : Bool) (i : N L) (l : Agree Q T F s j A v j' B w i.val) : α s i = β s i := by
    by_cases b : i < bound R z'
    · simp only [β,if_pos b,α]
      split
      next c =>
        exact l _ (Live.inside Q p s c) _ (Live.inside Q q s b)
          ((value_iff Q T s p).mpr ⟨c,rfl⟩) ((value_iff Q T s q).mpr ⟨b,rfl⟩)
      rfl
    exact (if_neg b).symm
  have m : Form.Same y α β := ⟨fun i => same false i (h _ i.property).1,
    fun i l => same true i ((h _ i.property).2 (fun r => l (Subtype.ext r)))⟩
  exact (Live.eval Q r p (τ:=α) (fun _ _ u => (if_pos u).symm)).trans
    ((e _ _ m).trans (Live.eval Q r q (τ:=β) (fun _ _ u => (if_pos u).symm)).symm)

end
end R5TranslateMatrix
