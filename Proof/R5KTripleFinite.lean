import R5KTripleBatch

/-! Finitely many price instances, even though the graph need not be decidable. -/
set_option autoImplicit false
namespace R5KTriple
open QB QB.History R5KCollapse R5KCollapse.Route
variable {X : Type}

private theorem rows (S : Finset X) (t : Row Unit) :
    Set.Finite {a : Row X | moveRow (fun _ => ()) id a = t ∧
      ∀ x, a.second = .label x → x ∈ S} := by
  rcases t with ⟨p,s⟩
  cases s with
  | star =>
    apply (Set.finite_singleton (⟨p,.star⟩ : Row X)).subset
    rintro ⟨a,b⟩ ⟨e,_⟩
    cases b <;> simp_all [moveRow,moveSecond]
  | pos i =>
    apply (Set.finite_singleton (⟨p,.pos i⟩ : Row X)).subset
    rintro ⟨a,b⟩ ⟨e,_⟩
    cases b <;> simp_all [moveRow,moveSecond]
  | label u =>
    apply (S.finite_toSet.image fun x => (⟨p,.label x⟩ : Row X)).subset
    rintro ⟨a,b⟩ ⟨e,k⟩
    cases b with
    | label y =>
      have l : a = p := by simpa [moveRow] using congrArg Row.first e
      exact ⟨y,k y rfl,by rw [l]⟩
    | _ => simp [moveRow,moveSecond] at e

theorem instances (S : Finset X) (t : Word Unit) :
    Set.Finite {q : Word X | shape q = t ∧ Supported (· ∈ S) q} := by
  induction t with
  | nil =>
    apply (Set.finite_singleton ([] : Word X)).subset
    rintro (_|⟨a,q⟩) ⟨e,_⟩
    · rfl
    contradiction
  | cons a t ih =>
    apply (((rows S a).prod ih).image fun x => x.1 :: x.2).subset
    rintro (_|⟨b,q⟩) ⟨e,k⟩
    · contradiction
    obtain ⟨i,j⟩ := List.cons.inj e
    exact ⟨(b,q),⟨⟨i,fun x hx => k x ⟨_,List.mem_cons_self,hx⟩⟩,
      ⟨j,fun x ⟨r,hr,m⟩ => k x ⟨_,List.mem_cons_of_mem _ hr,m⟩⟩⟩,rfl⟩

def Marked (S : Finset X) (I : Finset (Word Unit)) (q : Word X) :=
  shape q ∈ I ∧ Supported (· ∈ S) q

theorem marked_finite (S : Finset X) (I : Finset (Word Unit)) :
    Set.Finite {q | Marked S I q} := by
  apply (I.finite_toSet.biUnion (fun t _ => instances S t)).subset
  rintro q ⟨m,k⟩
  exact Set.mem_biUnion m ⟨rfl,k⟩

variable {n : ℕ} {P : Route n} {S : Finset P.Name} {I : Finset (Word Unit)}
  {c d : P.Name} {q : Word P.Name} {f : P.Name → P.Name}

structure Mirror (S : Finset P.Name) (I : Finset (Word Unit)) (c d : P.Name)
    (q : Word P.Name) (f : P.Name → P.Name) : Prop where
  mono : ∀ {a b}, a ∈ S → b ∈ S → a < b → f a < f b
  below : ∀ {a}, a ∈ S → f a < c
  fixed : ∀ {a}, a ∈ S → a < c → f a = a
  left : ∀ {a}, a ∈ S → f a ≤ a
  inside : ∀ {a b p}, a ∈ S → b ∈ S → Marked S I p → E P p a b → E P (rename f p) (f a) (f b)
  terminal : ∀ {a p}, a ∈ S → Marked S I p → Cheaper p q → E P p a d → E P (rename f p) (f a) c

theorem mirror_edge (fair : P.Fair) (ctrl : P.Edge c d q) (high : Cheaper (Z 0) q)
    (I : Finset (Word Unit)) (lt : ∀ a ∈ S, a < d) : ∃ f, Mirror S I c d q f := by
  let R : Set P.Triple := {t | t.1 ∈ S ∧ (t.2.1 ∈ S ∨ t.2.1 = d) ∧ Marked S I t.2.2 ∧
    E P t.2.2 t.1 t.2.1 ∧ Limit d q t.2.1 t.2.2}
  have fin : R.Finite := by
    apply (S.finite_toSet.prod ((S.finite_toSet.union (Set.finite_singleton d)).prod
      (marked_finite S I))).subset
    exact fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩
  have mem (t : P.Triple) : t ∈ fin.toFinset.toList ↔ t ∈ R :=
    Finset.mem_toList.trans fin.mem_toFinset
  obtain ⟨f,m,b,h,l,g⟩ := reflect_batch fair ctrl high S lt fin.toFinset.toList
    fun t ht => ((mem t).mp ht).2.2.2
  refine ⟨f,⟨fun ha hb => m _ ha _ hb,fun ha => b _ ha,fun ha => h _ ha,fun ha => l _ ha,?_,?_⟩⟩
  · intro a y p ha hy hp e
    have v := g (a,y,p) ((mem _).mpr ⟨ha,.inl hy,hp,e,.inl (lt _ hy)⟩)
    simpa only [dst,if_neg (lt _ hy).ne] using v
  · intro a p ha hp k e
    have v := g (a,d,p) ((mem _).mpr ⟨ha,.inr rfl,hp,e,.inr ⟨rfl,k⟩⟩)
    simpa only [dst,if_true] using v

theorem Marked.image (h : Marked S I q) (f : P.Name → P.Name) : Marked (S.image f) I (rename f q) := by
  refine ⟨by rw [shape_rename]; exact h.1,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := rename_visible.mp hy
  exact Finset.mem_image_of_mem _ (h.2 _ hx)

end R5KTriple
