import R5KBandsIterateGlobal
import TBMS.PTO.Levels

/-! 冻结早名。控制和请求均可取同价路径，按一次有限表反射。 -/
set_option autoImplicit false
noncomputable section
namespace R5TriLower
open R5KLowerRestart R5KLowerRestart.FairRun R5KBandsIterate
open R5KPriceRanks.Moving (C val)
open OmegaY.PTO Ordinal TBMS.PTO
open scoped Classical
variable {L : ℕ → ℕ → Prop} {p E t : C}

structure Labels (L : ℕ → ℕ → Prop) (t : C) where
  f : ℕ → C
  lt : ∀ {i j}, L i j → f i < f j
  bound : ∀ i, f i < t

namespace Labels
variable (e : Labels L t)

def arrow (i : ℕ) (x y : C) : Prop :=
  t < x ∧ route.E (toll (e.f i)) (val x) (val y)

theorem cheap {i j : ℕ} (l : L i j) : route.Cheaper (toll (e.f i)) (toll (e.f j)) :=
  R5KPriceRanks.Moving.cheaper (.inr ⟨rfl,headKey_lt (e.lt l) _ _⟩)

theorem move {n : ℕ} (u : Fin n → C) (c : Fin n) {θ : ℕ} {y : C} (J : Finset ℕ)
    (m : StrictMono u) (b : ∀ i, u i < y) (ctrl : e.arrow θ (u c) y) :
    ∃ v : Fin n → C, StrictMono v ∧ (∀ i, v i < u c) ∧ (∀ i, i < c → v i = u i) ∧
      (∀ i ∈ J, ∀ a b, e.arrow i (u a) (u b) → e.arrow i (v a) (v b)) ∧
      (∀ i ∈ J, L i θ → ∀ a, e.arrow i (u a) y → e.arrow i (v a) (u c)) := by
  let S := Insert.insert (val t) ((J.image (val ∘ e.f)) ∪ Finset.univ.image (val ∘ u))
  have mt : val t ∈ S := Finset.mem_insert_self ..
  have ml (i) (hi : i ∈ J) : val (e.f i) ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image_of_mem (val ∘ e.f) hi))
  have mu (a) : val (u a) ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_image_of_mem (val ∘ u) (Finset.mem_univ a)))
  have small : ∀ x ∈ S, x < val y := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ctrl.1.trans (b c)
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact (e.bound i).trans (ctrl.1.trans (b c))
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact b a
  let T := ((S ×ˢ (Insert.insert (val y) S) ×ˢ J.image (toll ∘ e.f)).filter
    (Route.Request (val y) (toll (e.f θ)))).toList
  obtain ⟨g,mono,below,fix,_,send⟩ := Route.paths fair ctrl.2 S small T
    (fun _ h => (Finset.mem_filter.mp (Finset.mem_toList.mp h)).2)
  let v (a : Fin n) : C := ⟨⟨g (val (u a)),(below _ (mu a)).trans (u c).val.property⟩,
    lt_trans (show (⟨g (val (u a)),_⟩ : R5KFullRoute.D) < (u c).val from below _ (mu a)) (u c).property⟩
  have high (a) (h : t < u a) : t < v a := by
    change val t < g (val (u a))
    exact (fix _ mt ctrl.1).symm.trans_lt (mono mt (mu a) h)
  have keep (i) (hi : i ∈ J) (a) (z) (hz : z ∈ Insert.insert (val y) S)
      (h : route.E (toll (e.f i)) (val (u a)) z) (l : Route.Limit (val y) (toll (e.f θ)) z (toll (e.f i))) :
      route.E (toll (e.f i)) (val (v a)) (Route.dst (val (u c)) (val y) g z) := by
    have r := send (val (u a),z,toll (e.f i)) (Finset.mem_toList.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨mu a,Finset.mem_product.mpr ⟨hz,Finset.mem_image_of_mem (toll ∘ e.f) hi⟩⟩,h,l⟩))
    rw [← fixedCost g (fix _ (ml i hi) ((e.bound i).trans ctrl.1))]
    exact r
  refine ⟨v,fun a b h => mono (mu a) (mu b) (m h),fun a => below _ (mu a),
    fun a h => Subtype.ext (Subtype.ext (fix _ (mu a) (m h))),?_,?_⟩
  · intro i hi a d h
    refine ⟨high _ h.1,?_⟩
    have r := keep i hi a _ (Finset.mem_insert_of_mem (mu d)) h.2 (.inl (b d))
    rw [Route.dst,if_neg (small _ (mu d)).ne] at r
    exact r
  intro i hi l a h
  refine ⟨high _ h.1,?_⟩
  have r := keep i hi a _ (Finset.mem_insert_self ..) h.2 (.inr ⟨rfl,e.cheap l⟩)
  rw [Route.dst,if_pos rfl] at r
  exact r

def freeze (h : t < p) (a : Root p p E) : Static L ((· < ·) : C → C → Prop) where
  edge := e.arrow
  p := p
  E := E
  lt := a.2.lt
  valid := fun s => Route.E.lt s.2
  weaken := fun {_ j _ _} s l => ⟨s.1,s.2.lower fair (R5KPriceRanks.Moving.legal
    ((axis_fits ..).mpr ((e.bound j).trans s.1).le)) (e.cheap l)⟩
  trans := fun u v => ⟨u.1,u.2.trans v.2⟩
  initial i := ⟨h,.single (a.2.lower fair (R5KPriceRanks.Moving.legal
    ((axis_fits ..).mpr ((e.bound i).trans h).le)) (R5KPriceRanks.Moving.cheaper
      (.inr ⟨rfl,headKey_lt ((e.bound i).trans h) _ _⟩)))⟩
  reflect := fun {_} f c {_ _} J m b ctrl => e.move f c J (fun _ _ l => m _ _ l) b ctrl |>.imp
    fun _ w => ⟨fun _ _ l => w.1 l,w.2⟩
end Labels

theorem static_of_type [IsWellOrder ℕ L] (l : type L < A) :
    Nonempty (Static L ((· < ·) : C → C → Prop)) := by
  obtain ⟨t,ht⟩ := name ord l
  choose f hf using fun i => name ord ((typein_lt_type L i).trans l)
  let e : Labels L t := ⟨f,fun {i j} h => (inc ord).lt_iff_lt.mp (by rw [hf,hf]; exact (typein_lt_typein L).mpr h),
    fun i => (inc ord).lt_iff_lt.mp (by rw [hf,ht];exact typein_lt_type L i)⟩
  obtain ⟨_,_,h,a,_⟩ := joint ord _ l [t]
  exact ⟨e.freeze (h _ List.mem_cons_self) a⟩

#print axioms static_of_type
end R5TriLower
