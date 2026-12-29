import R5KTripleFinite
import R5KTripleContract

/-! Work backwards along an unchanged controlling path. -/
set_option autoImplicit false
namespace R5KTriple
open QB QB.History R5KCollapse
variable {n : ℕ} {P : Route n} {S : Finset P.Name} {I : Finset (Word Unit)}
  {c d y : P.Name} {q : Word P.Name} {f g : P.Name → P.Name}

theorem Mirror.compose (a : Mirror S I y d q f) (b : Mirror (S.image f) I c y q g) (cy : c < y) :
    Mirror S I c d q (g ∘ f) := by
  have mem {u} (h : u ∈ S) : f u ∈ S.image f := Finset.mem_image_of_mem _ h
  refine ⟨fun ha hb l => b.mono (mem ha) (mem hb) (a.mono ha hb l),fun ha => b.below (mem ha),
    ?_,fun ha => (b.left (mem ha)).trans (a.left ha),?_,?_⟩
  · intro u hu l
    have eq := a.fixed hu (l.trans cy)
    exact (b.fixed (mem hu) (eq.trans_lt l)).trans eq
  · intro u v p hu hv hp e
    rw [← rename_twice]
    exact b.inside (mem hu) (mem hv) (hp.image f) (a.inside hu hv hp e)
  · intro u p hu hp l e
    rw [← rename_twice]
    exact b.terminal (mem hu) (hp.image f) (left_lt l fun i hi => a.left (hp.2 _ hi))
      (a.terminal hu hp l e)

theorem mirror (fair : P.Fair) (ctrl : E P q c d) (high : Cheaper (Z 0) q)
    (I : Finset (Word Unit)) (lt : ∀ a ∈ S, a < d) : ∃ f, Mirror S I c d q f := by
  induction ctrl generalizing S with
  | single h => exact mirror_edge fair h high I lt
  | @tail y _ t h ih =>
    obtain ⟨f,a⟩ := mirror_edge fair h high I lt
    have l : ∀ u ∈ S.image f, u < y := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      exact a.below hv
    obtain ⟨g,b⟩ := ih l
    exact ⟨_,a.compose b (E.lt t)⟩

variable {w v : World P}

theorem Mirror.realize (a : Mirror w.S I c w.d q f) (hc : c ∈ w.S)
    (inc : w.I ⊆ I) (image : ∀ u ∈ w.S, f u ∈ v.S) (shapes : w.I ⊆ v.I)
    (endpt : v.d = c) (same : v.A = w.A) : Reflection w v c q f := by
  have full (x : P.Name) : Place w v x f := by
    refine ⟨fun h => image _ h.1,fun h k => a.mono h.1 k.1,fun h => a.left h.1,shapes,
      by rw [same],?_⟩
    intro i j p hi hj hp e
    exact a.inside hi.1 hj.1 ⟨inc hp.1,fun u hu => (hp.2 u hu).1⟩ e
  refine ⟨⟨full _,?_⟩,endpt,same,a.fixed,⟨full _,hc,endpt.le,?_⟩⟩
  · intro u p hu hp l e
    rw [endpt]; exact a.terminal hu ⟨inc hp.1,hp.2⟩ l e
  · intro u p hu hp e
    have eq : rename f p = p := rename_same fun i hi => a.fixed (hp.2 i hi).1 (hp.2 i hi).2
    rwa [endpt,eq,a.fixed hu.1 hu.2]

theorem reflect (fair : P.Fair) (hc : c ∈ w.S) (ctrl : E P q c w.d) (high : Cheaper (Z 0) q) :
    ∃ v f, Reflection w v c q f := by
  obtain ⟨f,a⟩ := mirror fair ctrl high w.I w.below
  let v : World P := ⟨c,w.S.image f,w.I,w.A,by
    intro u hu
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hu
    exact a.below hy,w.nonempty⟩
  exact ⟨v,f,a.realize hc (Finset.Subset.refl _) (fun _ h => Finset.mem_image_of_mem _ h)
    (Finset.Subset.refl _) rfl rfl⟩

end R5KTriple
