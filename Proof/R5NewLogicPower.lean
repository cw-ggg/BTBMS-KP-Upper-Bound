import R5NewLogicComplete
import Mathlib.Order.Zorn

/-! 一阶关系语言直接在序列上取超幂。无内建等号，所以无需求商。 -/
set_option autoImplicit false
namespace R5NewLogic

abbrev Test := ℕ → Prop

structure Proper (U : Set Test) : Prop where
  top : (fun _ => True) ∈ U
  meet {a b} : a ∈ U → b ∈ U → (fun n => a n ∧ b n) ∈ U
  up {a b} : a ∈ U → (∀ n, a n → b n) → b ∈ U
  some {a} : a ∈ U → ∃ n, a n

def tail : Set Test := {p | ∃ i, ∀ j, i ≤ j → p j}

theorem tail_proper : Proper tail where
  top := ⟨0,fun _ _ => trivial⟩
  meet := by
    rintro a b ⟨i,h⟩ ⟨j,k⟩
    exact ⟨max i j,fun n l => ⟨h n ((le_max_left ..).trans l),k n ((le_max_right ..).trans l)⟩⟩
  up := by rintro a b ⟨i,h⟩ k; exact ⟨i,fun n l => k n (h n l)⟩
  some := by rintro a ⟨i,h⟩; exact ⟨i,h i le_rfl⟩

structure Ultra where
  U : Set Test
  proper : Proper U
  large : tail ⊆ U
  either (p : Test) : p ∈ U ∨ (fun n => ¬p n) ∈ U

theorem free : Nonempty Ultra := by
  have chain (c : Set (Set Test)) (h : c ⊆ {U | Proper U})
      (t : IsChain (· ⊆ ·) c) (e : c.Nonempty) : ∃ V ∈ {U | Proper U}, ∀ A ∈ c, A ⊆ V := by
    let V : Set Test := {a | ∃ A ∈ c, a ∈ A}
    obtain ⟨A,m⟩ := e
    have good {B} (g : B ∈ c) : Proper B := h g
    refine ⟨V,⟨⟨A,m,(good m).top⟩,?_,?_,?_⟩,fun B b x y => ⟨B,b,y⟩⟩
    · rintro p q ⟨B,b,x⟩ ⟨C,d,y⟩
      rcases t.total b d with l|l
      · exact ⟨C,d,(good d).meet (l x) y⟩
      exact ⟨B,b,(good b).meet x (l y)⟩
    · rintro p q ⟨B,b,x⟩ f; exact ⟨B,b,(good b).up x f⟩
    rintro p ⟨B,b,x⟩; exact (good b).some x
  obtain ⟨U,g,m⟩ := zorn_subset_nonempty {U | Proper U} chain tail tail_proper
  have h : Proper U := m.1
  refine ⟨⟨U,h,g,?_⟩⟩
  intro p
  by_cases b : (fun n => ¬p n) ∈ U
  · exact Or.inr b
  let V : Set Test := {q | ∃ r ∈ U, ∀ n, r n → p n → q n}
  have l : U ⊆ V := fun r a => ⟨r,a,fun _ t _ => t⟩
  have f : Proper V := by
    refine ⟨l h.top,?_,?_,?_⟩
    · rintro x y ⟨r,c,e⟩ ⟨s,d,k⟩
      exact ⟨_,h.meet c d,fun n a t => ⟨e n a.1 t,k n a.2 t⟩⟩
    · rintro x y ⟨r,c,e⟩ i
      exact ⟨r,c,fun n a t => i n (e n a t)⟩
    rintro x ⟨r,c,e⟩
    by_contra i
    exact b (h.up c fun n a t => i ⟨n,e n a t⟩)
  exact .inl ((show V ⊆ U from m.2 f l) ⟨_,h.top,fun _ _ t => t⟩)

namespace Ultra
variable (F : Ultra) {D : Type}

theorem neg (p : Test) : (fun i => ¬p i) ∈ F.U ↔ p ∉ F.U := by
  refine ⟨fun u v => ?_,fun v => (F.either p).resolve_left v⟩
  obtain ⟨_,h,k⟩ := F.proper.some (F.proper.meet u v)
  exact h k

theorem and (p q : Test) : (fun i => p i ∧ q i) ∈ F.U ↔ p ∈ F.U ∧ q ∈ F.U :=
  ⟨fun h => ⟨F.proper.up h (fun _ => And.left),F.proper.up h (fun _ => And.right)⟩,
    fun h => F.proper.meet h.1 h.2⟩

theorem or (p q : Test) : (fun i => p i ∨ q i) ∈ F.U ↔ p ∈ F.U ∨ q ∈ F.U := by
  refine ⟨fun h => ?_,fun e => e.elim (fun x => F.proper.up x fun _ => Or.inl)
    (fun x => F.proper.up x fun _ => Or.inr)⟩
  rcases F.either p with a|a
  · exact .inl a
  exact .inr (F.proper.up (F.proper.meet h a) fun _ t => t.1.resolve_left t.2)

theorem ex (d : D) (P : ℕ → D → Prop) :
    (fun i => ∃ x, P i x) ∈ F.U ↔ ∃ f : ℕ → D, (fun i => P i (f i)) ∈ F.U := by
  have h (i) : ∃ x, (∃ y, P i y) → P i x := by
    by_cases e : ∃ y, P i y
    · exact ⟨_,fun _ => Classical.choose_spec e⟩
    exact ⟨d,fun t => (e t).elim⟩
  choose f a using h
  exact ⟨fun e => ⟨f,F.proper.up e a⟩,fun ⟨f,e⟩ => F.proper.up e fun i v => ⟨f i,v⟩⟩

theorem all (d : D) (P : ℕ → D → Prop) :
    (fun i => ∀ x, P i x) ∈ F.U ↔ ∀ f : ℕ → D, (fun i => P i (f i)) ∈ F.U := by
  refine ⟨fun e f => F.proper.up e fun i v => v (f i),?_⟩
  intro g
  by_contra b
  have e := (F.neg _).mpr b
  have h := F.proper.up e (b:=fun i => ∃ x, ¬P i x) (fun _ => not_forall.mp)
  obtain ⟨f,u⟩ := (F.ex d _).mp h
  exact (F.neg _).mp u (g f)

def atIndex (i : ℕ) (a : List (ℕ → D)) := a.map fun f => f i

def power (R : Relations D) : Relations (ℕ → D) := fun r a => (fun i => R r (atIndex i a)) ∈ F.U

theorem projection (d : ℕ → D) (a : List (ℕ → D)) (xs : List ℕ) (i : ℕ) :
    atIndex i (args d a xs) = args (d i) (atIndex i a) xs := by
  simp only [atIndex,args,List.map_map,Function.comp_def]
  exact List.map_congr_left fun j _ => (List.getD_map a d (n:=j) (fun f => f i)).symm

theorem los (R : Relations D) (d : ℕ → D) (a : List (ℕ → D)) (p : Form) :
    p.holds (F.power R) d a ↔ (fun i => p.holds R (d i) (atIndex i a)) ∈ F.U := by
  induction p generalizing a with
  | pos => simp only [Form.holds,power,projection]
  | neg => simp only [Form.holds,power,projection,F.neg]
  | and p q l r => simp only [Form.holds,F.and,l,r]
  | or p q l r => simp only [Form.holds,F.or,l,r]
  | all p ih =>
    simp only [Form.holds]
    rw [F.all (d 0)]
    exact forall_congr' fun f => ih (f :: a)
  | ex p ih =>
    simp only [Form.holds]
    rw [F.ex (d 0)]
    exact exists_congr fun f => ih (f :: a)

theorem collect (P : ℕ → ℕ → D → Prop)
    (h : ∀ i, ∃ f : ℕ → D, ∀ j ≤ i, (fun n => P n j (f n)) ∈ F.U) :
    ∃ f : ℕ → D, ∀ j, (fun n => P n j (f n)) ∈ F.U := by
  classical
  choose f b using h
  let Q (n i : ℕ) := ∀ j ≤ i, P n j (f i n)
  have a (i : ℕ) : (fun n => Q n i) ∈ F.U := by
    have u (k : ℕ) (v : k ≤ i) : (fun n => ∀ j ≤ k, P n j (f i n)) ∈ F.U := by
      induction k with
      | zero => exact F.proper.up (b i 0 v) (by intro n e j l; rw [show j = 0 by omega]; exact e)
      | succ k ih =>
        apply F.proper.up (F.proper.meet (ih (by omega)) (b i (k+1) v))
        intro n e j l
        rcases Nat.eq_or_lt_of_le l with rfl|t
        · exact e.2
        exact e.1 j (Nat.le_of_lt_succ t)
    exact u i le_rfl
  refine ⟨fun n => f (Nat.findGreatest (Q n) n) n,fun j => ?_⟩
  have l : (fun n => j ≤ n) ∈ F.U := F.large ⟨j,fun _ t => t⟩
  apply F.proper.up (F.proper.meet l (a j))
  intro n t
  exact Nat.findGreatest_spec t.1 t.2 j (Nat.le_findGreatest t.1 t.2)
end Ultra

variable {D : Type}

def Definable (R : Relations D) (d : D) (P : D → Prop) :=
  ∃ p : Form, ∃ a : List D, ∀ x, P x ↔ p.holds R d (x :: a)

def Saturated (R : Relations D) (d : D) :=
  ∀ P : ℕ → D → Prop, (∀ i, Definable R d (P i)) → (∀ i, ∃ x, ∀ j ≤ i, P j x) → ∃ x, ∀ i, P i x

theorem Ultra.saturated (F : Ultra) (R : Relations D) (d : ℕ → D) : Saturated (F.power R) d := by
  intro P g h
  unfold Definable at g
  choose p a e using g
  let Q (n i : ℕ) (y : D) := (p i).holds R (d n) (y :: Ultra.atIndex n (a i))
  have t (i) (f : ℕ → D) : P i f ↔ (fun n => Q n i (f n)) ∈ F.U :=
    (e i f).trans (F.los R d (f :: a i) (p i))
  have u (i) : ∃ f : ℕ → D, ∀ j ≤ i, (fun n => Q n j (f n)) ∈ F.U := by
    obtain ⟨f,l⟩ := h i
    exact ⟨f,fun j b => (t j f).mp (l j b)⟩
  obtain ⟨f,v⟩ := F.collect Q u
  exact ⟨f,fun j => (t j f).mpr (v j)⟩

abbrev Domain := ℕ → ℕ

theorem Search.compact {T : Theory}
    (h : ∀ R : Relations Domain, Saturated R (fun _ => 0) →
      (∀ i, (T i).holds R (fun _ => 0) []) → False) : ∃ d, Search.refuted T d = true := by
  apply Search.complete
  intro R e
  obtain ⟨F⟩ := free
  apply h (F.power R) (F.saturated _ _)
  intro i
  exact (F.los _ _ _ _).mpr (F.proper.up F.proper.top fun _ _ => e i)
end R5NewLogic
