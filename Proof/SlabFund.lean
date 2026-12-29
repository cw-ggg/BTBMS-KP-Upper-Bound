import Slab

/-! A common guard for every finite self-attachment gives a cost for the whole limit. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Further
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked More
open scoped Ordinal
noncomputable section
variable {δ : Bands}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j n : ℕ} {C D : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {α β : Ordinal.{0}}

theorem pool_limit (s : Strong W (insert x S) α) (d : ∀ t ∈ S, W.edge j x t) (b : Below S z)
    (e : W.edge n x z) (f : ℕ → Ordinal.{0})
    (h : ∀ {x z C}, W.edge n x z → Pool W C j x α → ∀ i, Pool W C j x (f i)) :
    Strong W (insert x (insert z S)) (⨆ i, f i) := by
  obtain ⟨K,keep⟩ := s.support
  rw [Strong]
  refine ⟨insert n (insert j K),fun g c C a u hu => ?_⟩
  have mx : x ∈ insert x (insert z S) := by simp
  have mz : z ∈ insert x (insert z S) := by simp
  have sub : S ⊆ insert x (insert z S) := (Finset.subset_insert ..).trans (Finset.subset_insert ..)
  have ez := c.keep n (by simp) x mx z mz e
  have s' := keep g (c.restrict ((Finset.subset_insert ..).trans (Finset.subset_insert ..))
    (Finset.insert_subset_insert _ (Finset.subset_insert ..)))
  rw [Finset.image_insert] at s'
  have p : Pool W C j (g x) α := by
    refine Pool.start s' (fun _ ht => a _ (Finset.image_mono g sub ht)) ez ?_ ?_
    · intro t ht
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ht
      exact c.keep _ (by simp) _ mx _ (sub hr) (d _ hr)
    intro t ht
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ht
    exact c.inc _ (sub hr) _ mz (b _ hr)
  have gx := Finset.mem_image_of_mem g mx
  obtain ⟨i,hi⟩ := Ordinal.lt_iSup_iff.mp hu
  obtain ⟨T,t,l,w⟩ := h ez p i C ⟨a _ gx,fun _ h _ => h⟩
  exact ⟨g x,⟨_,gx,le_rfl⟩,a _ gx,T,t,l,w.down hi.le⟩

theorem slab_move {u m : ℕ} {f : ℕ → ℕ} (l : Nested.Lift f u m) :
    (slab u).map (pushLine f) = slab (u+m) := by
  have a := Next.box.move l
  change (Next.resetRows u).map (pushLine f) = Next.resetRows (u+m) at a
  have h (i : ℕ) (p : 0 < i) : f (u+i) = u+m+i := by rw [l.high _ (by omega)];omega
  simp only [slab,List.map_append,a,lead,List.map_cons,List.map_nil,pushLine,l.zero,l.one,
    h 1 (by decide),h 2 (by decide),show f (u+4+1) = u+m+4+1 from h 5 (by decide)]

def root : Next.Root where
  body := slab
  nz := by intro u; simp [slab,lead]
  move := slab_move

theorem sprout_cost [IsWellOrder ℕ L] (o : Inner W k q ρ δ j n) (v : 0 < V.length)
    (s : Strong W (insert x S) (R V)) (d : ∀ t ∈ S, W.edge j x t) (b : Below S z)
    (e : W.edge n x z) (p : Path IBLP.D (sprout V)) :
    Strong W (insert x (insert z S)) (R (sprout V)) := by
  rw [sprout_rank p]
  exact pool_limit s d b e _ (fun e' a i => a.joint_rep o e' v p (i+2))

theorem slab_fund [IsWellOrder ℕ L] (o : Inner W k q ρ δ j n) : Next.Fund root W j n := by
  intro x z v S V l st low xz _ b p
  apply (sprout_cost o l st low b xz p).mono
  exact Finset.insert_subset_insert _ (Finset.insert_subset (by simp) Finset.subset_union_left)

#print axioms pool_limit
#print axioms slab_move
#print axioms sprout_cost
#print axioms slab_fund
end
end OrdinalBridge.TbmsLower.Higher.Multi.Further
