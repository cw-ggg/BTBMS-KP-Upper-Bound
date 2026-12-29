import R5KFairMobilePairsMap
set_option autoImplicit false
noncomputable section
namespace R5KFairMobilePairs
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open Raw
variable {l r : List X} {f g : X → X}
def names (x : Raw) := x.pts.flatMap fun p => p.key.names
@[simp] theorem names_act (x : Raw) (f : X → X) : names (act (place f) x) = (names x).map f := by
  simp only [names,pts_act,List.flatMap_map,List.map_flatMap]; rfl
@[simp] theorem cap_names (l : List X) (n : ℕ) : names (cap ⟨⟨l⟩,n⟩) = l := by simp [names,pts]

def Fiber (l : List X) := {x : Raw // Valid x ∧ names x = l}
def spot (l : List X) (n : ℕ) : Fiber l := ⟨cap ⟨⟨l⟩,n⟩,leaf_ok _,cap_names l n⟩
def origin (n : ℕ) : Fiber [] := ⟨Raw.pure n,leaf_ok _,rfl⟩

theorem fiber_count (l : List X) : Countable (Fiber l) := by
  classical
  let A := {x // x ∈ l}
  letI : Fintype A := (List.finite_toSet l).fintype
  letI : Countable A := inferInstance
  let send (u : List (List A × ℕ)) := u.map fun a => (⟨⟨a.1.map Subtype.val⟩,a.2⟩ : Point)
  have rep (x : Fiber l) : ∃ u, send u = x.val.pts := by
    have h (t : List Point) (s : t ⊆ x.val.pts) : ∃ u, send u = t := by
      induction t with
      | nil => exact ⟨[],rfl⟩
      | cons p t ih =>
        obtain ⟨u,rfl⟩ := ih (fun _ i => s (List.mem_cons_of_mem _ i))
        have m (a) (i : a ∈ p.key.names) : a ∈ l := by
          rw [← x.property.2]; exact List.mem_flatMap.mpr ⟨p,s List.mem_cons_self,i⟩
        refine ⟨(p.key.names.attach.map (fun a => (⟨a.val,m _ a.property⟩ : A)),p.num)::u,?_⟩
        simp only [send,List.map_cons,List.map_map]; rw [show (Subtype.val ∘ (fun a : {x // x ∈ p.key.names} => (⟨a.val,m _ a.property⟩ : A))) = Subtype.val from rfl,List.attach_map_subtype_val]
    exact h _ (List.Subset.refl _)
  choose c e using rep
  apply Function.Injective.countable (f := fun x : Fiber l => (x.val.shape,c x))
  intro x y h
  exact Subtype.ext (Raw.inj (congrArg Prod.fst h) (by rw [← e,← e,show c x = c y from congrArg Prod.snd h]))

def en (l : List X) : ℕ ≃ Fiber l := by
  haveI := fiber_count l
  letI := Encodable.ofCountable (Fiber l)
  letI := Infinite.of_injective (spot l) (by
    intro x y e; simpa [spot,cap] using congrArg Subtype.val e)
  letI := Denumerable.ofEncodableOfInfinite (Fiber l)
  exact (Denumerable.eqv _).symm
open scoped Classical in
def init (l : List X) := (en l).trans (Equiv.swap (en l 0) (spot l 0))
open scoped Classical in
def init0 := (en []).trans (Equiv.swap (en [] 0) (origin 0))
open scoped Classical in
def initial := init0.trans (Equiv.swap (init0 1) (origin 1))
@[simp] theorem origin_zero : initial 0 = origin 0 := by
  classical
  have e : init0 0 = origin 0 := Equiv.swap_apply_left _ _
  have t : init0 0 ≠ origin 1 := by rw [e]; intro j; cases (congrArg Subtype.val j)
  unfold initial; rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (init0.injective.ne (by decide)) t,e]
@[simp] theorem origin_one : initial 1 = origin 1 := by
  classical
  exact Equiv.swap_apply_left _ _
