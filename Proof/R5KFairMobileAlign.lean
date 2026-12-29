import R5KFairMobileBody
set_option autoImplicit false
noncomputable section
namespace R5KFairMobile
open Function R5KFairCompile R5KLogic R5KLowerGap Point
open R5KLowerRestart.FairRun (X)

structure Board (n : ℕ) (w : World) (s : Pairs) : Prop extends Fit n s where
  zero : (first,first) ∈ s
  left : ∀ i ∈ s, i.1.key.names = []
  right : ∀ i ∈ s, usable w i.2.key

def startSet : Pairs := {(first,first)}
theorem startBoard (n : ℕ) (w : World) : Board n w startSet := by
  refine ⟨⟨?_,?_⟩,Finset.mem_singleton_self _,?_,?_⟩
  · intro i a; obtain rfl := Finset.mem_singleton.mp a; exact fun _ _ => rfl
  · intro i a j b; obtain rfl := Finset.mem_singleton.mp a; obtain rfl := Finset.mem_singleton.mp b; rfl
  · intro i a; obtain rfl := Finset.mem_singleton.mp a; rfl
  intro i a; obtain rfl := Finset.mem_singleton.mp a; intro _ m; cases m

variable {n k : ℕ} {w v : World} {f : X → X} {s : Pairs}

def Aligns (s : Pairs) : U → Node → Prop
  | .inl i, .inl j => i = j
  | .inr i, .inr p => (⟨⟨[]⟩,i⟩,p) ∈ s
  | _,_ => False

theorem Aligns.sub {a : U} {x : Node} {r : Pairs} (h : Aligns s a x) (e : s ⊆ r) :
    Aligns r a x := by cases a <;> cases x <;> first | exact h | exact e h

theorem Board.down (b : Board (n+1) w s) : Board n w s := ⟨b.toFit.down,b.zero,b.left,b.right⟩

theorem Board.forth (b : Board (n+1) w s) (u : U) :
    ∃ x t, Avail w x ∧ s ⊆ t ∧ Board n w t ∧ Aligns t u (decode x) := by
  cases u with
  | inl a =>
    refine ⟨encode (.inl a),s,?_,Finset.Subset.refl _,b.down,?_⟩
    · intro _ m; cases m
    rw [decode_encode]; rfl
  | inr a =>
    let p : Point := ⟨⟨[]⟩,a⟩
    obtain ⟨y,⟨i,m,e⟩,h⟩ := b.toFit.more b.zero p
    have r : usable w y.key := e.symm ▸ b.right _ m
    refine ⟨encode (.inr y),insert (p,y) s,by rw [Avail,support]; exact r,Finset.subset_insert ..,
      ⟨h,Finset.mem_insert_of_mem b.zero,?_,?_⟩,by rw [decode_encode]; exact Finset.mem_insert_self ..⟩
    · intro a j; rcases Finset.mem_insert.mp j with rfl|j; rfl; exact b.left _ j
    intro a j; rcases Finset.mem_insert.mp j with rfl|j; exact r; exact b.right _ j

theorem Board.back (b : Board (n+1) w s) {x : Obj} (a : Avail w x) :
    ∃ u t, s ⊆ t ∧ Board n w t ∧ Aligns t u (decode x) := by
  rw [← encode_decode x] at a
  generalize decode x = z at a ⊢
  cases z with
  | inl i => exact ⟨.inl i,_,Finset.Subset.refl _,b.down,rfl⟩
  | inr p =>
    obtain ⟨y,⟨i,m,e⟩,h⟩ := b.toFit.back.more (Finset.mem_image_of_mem Prod.swap b.zero) p
    obtain ⟨j,mj,rfl⟩ := Finset.mem_image.mp m
    have r : y.key.names = [] := by rw [e]; exact b.left j mj
    have t : Fit n (insert (y,p) s) := by
      simpa only [Finset.image_insert,Finset.image_image,Prod.swap_prod_mk,show (Prod.swap ∘ Prod.swap : Point × Point → Point × Point) = id from rfl,
        Finset.image_id] using h.back
    refine ⟨.inr y.num,insert (y,p) s,Finset.subset_insert ..,⟨t,Finset.mem_insert_of_mem b.zero,?_,?_⟩,?_⟩
    · intro a j; rcases Finset.mem_insert.mp j with rfl|j; exact r; exact b.left _ j
    · intro u j; rcases Finset.mem_insert.mp j with rfl|j
      · rw [Avail,support] at a; exact a
      exact b.right _ j
    have eq : (⟨⟨[]⟩,y.num⟩ : Point) = y := by rw [← r]
    rw [Aligns,eq]; exact Finset.mem_insert_self ..

def moveSet (f : X → X) (s : Pairs) := s.image fun a => (a.1,place f a.2)

theorem Aligns.move {x : Obj} {a : U} (h : Aligns s a (decode x)) (f : X → X) :
    Aligns (moveSet f s) a (decode (shift f x)) := by
  rw [decode_shift]; generalize decode x = y at h ⊢
  cases a <;> cases y <;> first | exact h | exact Finset.mem_image_of_mem (fun a => (a.1,place f a.2)) h

@[simp] theorem high_place (n : ℕ) (p : Point) (f : X → X) : high n (place f p) = place f (high n p) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [high_succ,ih,high_succ]; rfl

theorem Board.move (b : Board n w s) (t : Keep w v k f) : Board n v (moveSet f s) := by
  refine ⟨⟨?_,?_⟩,Finset.mem_image_of_mem (fun a : Point × Point => (a.1,place f a.2)) b.zero,?_,?_⟩
  · intro u m j l; obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp m
    simp only [high_place]; exact b.low _ a j l
  · intro u m y e; obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp m; obtain ⟨j,d,rfl⟩ := Finset.mem_image.mp e
    simp only [high_place]; rw [b.highLt _ a _ d,place_lt t (by rw [high_key]; exact b.right _ a)
      (by rw [high_key]; exact b.right _ d)]
  · intro u m; obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp m; exact b.left i a
  intro u m; obtain ⟨i,a,rfl⟩ := Finset.mem_image.mp m
  intro x j; obtain ⟨y,e,rfl⟩ := List.mem_map.mp j; exact t.mem (whole (b.right _ a y e))

theorem Board.atomic {i j : U} {x y : Obj} (b : Board n w s)
    (a : Aligns s i (decode x)) (c : Aligns s j (decode y)) :
    (i = j ↔ x = y) ∧ (R (embed i) (embed j) ↔ R (decode x) (decode y)) := by
  have inj : Injective decode := LeftInverse.injective encode_decode
  rw [← inj.eq_iff (a := x) (b := y)]
  generalize decode x = u at a ⊢; generalize decode y = v at c ⊢
  cases i <;> cases u <;> cases j <;> cases v <;> simp only [Aligns] at a c <;>
    first | contradiction | subst_vars; simp [embed,R]
  have h := b.toFit.weaken (Nat.zero_le _)
  have e := h.highEq a c
  simpa only [high_zero,Point.mk.injEq,true_and] using And.intro e (h.highLt _ a _ c)
end R5KFairMobile
