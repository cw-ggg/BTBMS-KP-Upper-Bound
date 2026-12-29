import R5KFairCompileTrace
/-! Reflect a second time with the first image already in the finite support. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairMobile
open Function R5KFairCompile R5KLogic R5KLowerGap
open R5KLowerRestart.FairRun

variable {w v : World} {c a : X} {r q : ℕ} {f : X → X} {x y : Obj}

def Below (x : Obj) (c : X) := ∀ a ∈ x.2, a < c

theorem Below.move (b : Below x c) (h : Avail w x) (j : c ∈ w.S) (p : Keep w v r f) :
    Below (shift f x) (f c) := by
  intro a m; obtain ⟨t,k,rfl⟩ := List.mem_map.mp m
  exact p.mono (whole (h _ k)) (whole j) (b _ k)

theorem Below.back (h : Avail w x) (j : c ∈ w.S) (p : Keep w v r f)
    (b : Below (shift f x) (f c)) : Below x c := by
  intro a m
  have l := b (f a) (List.mem_map_of_mem m)
  by_contra! e
  rcases e.eq_or_lt with e|e
  · exact l.ne (congrArg f e.symm)
  exact l.not_ge (p.mono (whole j) (whole (h _ m)) e).le

theorem shift_same {g : X → X} (h : Avail w x) (b : Below x c)
    (eq : ∀ a ∈ w.S, a < c → f a = g a) : shift f x = shift g x :=
  Prod.ext rfl (List.map_congr_left fun a m => eq a (h _ m) (b _ m))

theorem reflectFix (m : c ∈ w.S) (e : Edge q c w.d.val) :
    ∃ v f, Keep w v q f ∧ v.d.val = c ∧ v.A = w.A ∧
      ∀ a ∈ w.S, a < c → f a = a := by
  obtain ⟨f,l,b,k,i,t⟩ := batches e (between q).1 (w.below _ m) w.S m w.below
    (Finset.range (w.L+1))
  let v : World := ⟨⟨c,(w.below _ m).trans w.d.property⟩,w.S.image f,by
    intro y h; obtain ⟨z,j,rfl⟩ := Finset.mem_image.mp h; exact b _ j,w.A,w.L⟩
  refine ⟨v,f,⟨⟨fun h => Finset.mem_image_of_mem f h.1,fun h j => l h.1 j.1,?_,
    Finset.Subset.refl _,le_rfl,fun h j a => i _ h.1 _ j.1 _ (Finset.mem_range.mpr
      (Nat.lt_succ_of_le a))⟩,fun h j a => t _ h _ (Finset.mem_range.mpr
        (Nat.lt_succ_of_le j)) (prices a)⟩,rfl,rfl,k⟩
  intro y h
  rcases lt_or_ge y c with d|d
  · exact (k _ h.1 d).le
  exact (b _ h.1).le.trans d

/-- Both placements go from the original world to one strictly earlier endpoint.
Every available object under the first placement fits below the second pivot. -/
theorem double (m : c ∈ w.S) (e : Edge q c w.d.val) (lt : r < q) (reg : r ≤ w.L) :
    ∃ v f g, Keep w v q f ∧ Keep w v q g ∧ v.d.val = c ∧ v.d < w.d ∧ v.A = w.A ∧
      Pay v r ∧ (∀ a ∈ w.S, a < c → f a = g a) ∧ (∀ a ∈ w.S, f a < g c) := by
  obtain ⟨u,f,h,d,_,t⟩ := reflectFix m e
  let z : World := ⟨w.d,w.S ∪ u.S,by
    intro a j; rcases Finset.mem_union.mp j with j|j
    · exact w.below a j
    exact (u.below _ j).trans (d.trans_lt (w.below _ m)),w.A,w.L⟩
  have inc : w.S ⊆ z.S := Finset.subset_union_left
  have sub : u.S ⊆ z.S := Finset.subset_union_right
  obtain ⟨v,g,k,d',s',t'⟩ := reflectFix (inc m) e
  have same : v.d = u.d := Subtype.ext (d'.trans d.symm)
  have fix (a : X) (j : a ∈ w.S) : g (f a) = f a :=
    t' _ (sub (h.mem (whole j))) (d ▸ u.below _ (h.mem (whole j)))
  have first : Keep w v q f := by
    refine ⟨⟨?_,h.mono,h.left,k.nums,k.reg,h.inside⟩,?_⟩
    · intro a j; rw [← fix _ j.1]; exact k.mem (whole (sub (h.mem j)))
    intro a i j l b ed; rw [same]; exact h.terminal j l b ed
  have second : Keep w v q g :=
    ⟨⟨fun j => k.mem (whole (inc j.1)),fun j l => k.mono (whole (inc j.1)) (whole (inc l.1)),
      fun j => k.left (whole (inc j.1)),k.nums,k.reg,
      fun j l => k.inside (whole (inc j.1)) (whole (inc l.1))⟩,fun j => k.terminal (inc j)⟩
  refine ⟨v,f,g,first,second,d',d'.trans_lt (w.below _ m),s',?_,?_,?_⟩
  · exact ⟨_,second.mem (whole m),second.terminal m reg lt (lower e lt.le)⟩
  · exact fun a j l => (t a j l).trans (t' a (inc j) l).symm
  intro a j
  rw [← fix _ j]
  exact k.mono (whole (sub (h.mem (whole j)))) (whole (inc m))
    (d ▸ u.below _ (h.mem (whole j)))
end R5KFairMobile
