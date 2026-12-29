import R5NewClockScene
import R5NewClockTags

/-! 标准外形的一阶公式。关系号无标准性限制，赋值只须在自由变量上相符。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
noncomputable section
namespace R5NewClock.Proof.Six
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open Pool Second Function
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {L : Obj D → Obj D → Prop}
    {g y : Obj D}

abbrev Person (B : Bool → Obj D) := {x // mem x (B false)}

def rel (B : Bool → Obj D) (V : Obj D → Obj D → Obj D → Prop) (u : ℕ → M.N)
    (k : ℕ) (x z : Person B) := V (natObj D (u k)) x.val z.val

def fits (F : Bool → Obj D) (y : Obj D) (σ : ℕ → Person B) (p : Formula) :=
  ∀ i, p.free false i → look F false y (natObj D (num R i)) (σ i).val

theorem bound_write (P : Pool W B F) (m : mem y (domain F)) (σ : ℕ → Person B) (n : ℕ) :
    ∃ z, mem z (domain F) ∧ ∀ i, i < n → look F false z (natObj D (num R i)) (σ i).val := by
  induction n with
  | zero => exact ⟨y,m,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨z,u,a⟩ := ih
    obtain ⟨w,v,c,r⟩ := P.write u (nat_mem D (num R n)) (σ n).property
    refine ⟨w,v,?_⟩
    intro i l
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|h
    · exact r
    exact (c _ _ (nat_mem D _) (fun e => h.ne ((numeral_eq R).mp e.2).symm) _
      (σ i).property).mp (a i h)

theorem bind {z : Obj D} {i : ℕ} {σ : ℕ → Person B} {p : Formula}
    (a : fits R F y σ (.ex i p)) (c : updates (change B F) false (num R i) y z)
    (x : Person B) (r : look F false z (natObj D (num R i)) x.val) :
    fits R F z (update σ i x) p := by
  intro j h
  by_cases e : j = i
  · subst j; rw [update_self]; exact r
  rw [update_of_ne e]
  exact (c _ _ (nat_mem D _) (fun b => e ((numeral_eq R).mp b.2).symm) _
    (σ j).property).mp (a j ⟨fun _ => e,h⟩)

variable (P : Pool W B F) (eq : Equations R (domain F) g (atoms R A B F V L) (change B F))
include P eq

theorem read (u : ℕ → M.N) (p : Formula) (h : p.firstOrder)
    (m : mem y (domain F)) (σ : ℕ → Person B) (a : fits R F y σ p) (η : ℕ → Person B → Prop) :
    Sat D g (R5TranslateEnd.encode R u p) y ↔ p.Real (rel B V u) (fun _ => True) σ η := by
  induction p generalizing y σ with
  | eq i j =>
    rw [R5TranslateEnd.encode,eq.atomic 0 (by decide) _ _ m,atom_eq R A,
      apply_iff P m (σ i).property (σ j).property (a i ⟨rfl,.inl rfl⟩) (a j ⟨rfl,.inr rfl⟩)]
    exact Subtype.ext_iff.symm
  | rel k i j =>
    rw [R5TranslateEnd.encode,eq.atomic 1 (by decide) _ _ m,atom_rel R A,
      apply_iff P m (σ i).property (σ j).property (a i ⟨rfl,.inl rfl⟩) (a j ⟨rfl,.inr rfl⟩)]
    rfl
  | mem | exSet => exact False.elim h
  | neg p ih =>
    rw [R5TranslateEnd.encode,eq.negation _ _ m,Formula.Real]
    exact not_congr (ih h m σ a)
  | and p q ih jh =>
    rw [R5TranslateEnd.encode,eq.conjunction _ _ _ m,Formula.Real]
    exact and_congr (ih h.1 m σ fun i b => a i (.inl b))
      (jh h.2 m σ fun i b => a i (.inr b))
  | ex i p ih =>
    rw [R5TranslateEnd.encode,show 5 = tag false from rfl,eq.quantifier _ _ _ _ m,Formula.Real]
    constructor
    · rintro ⟨z,n,c,v⟩
      obtain ⟨x,l,r⟩ := P.total n false (nat_mem D (num R i))
      exact ⟨⟨x,l⟩,(ih h n _ (bind R a c ⟨x,l⟩ r)).mp v⟩
    rintro ⟨x,v⟩
    obtain ⟨z,n,c,r⟩ := P.write m (nat_mem D (num R i)) x.property
    exact ⟨z,n,c,(ih h n _ (bind R a c x r)).mpr v⟩

theorem realize (u : ℕ → M.N) (p : Formula) (h : p.firstOrder)
    (v : Second.Valid (rel B V u) (fun _ => True) p) :
    Proof.Valid D (domain F) g (R5TranslateEnd.encode R u p) := by
  intro y m
  choose x b l using fun i => P.total m false (nat_mem D (num R i))
  let σ : ℕ → Person B := fun i => ⟨x i,b i⟩
  exact (read R A P eq u p h m σ (fun i _ => l i) (fun _ _ => False)).mpr
    (v _ _ fun _ => trivial)

theorem interpret (u : ℕ → M.N) (p : Formula) (h : p.firstOrder)
    (b : ∃ z, mem z (B true)) (v : Proof.Valid D (domain F) g (R5TranslateEnd.encode R u p)) :
    Second.Valid (rel B V u) (fun _ => True) p := by
  intro σ η _
  obtain ⟨y,m⟩ := P.exists_env (by rintro (_|_); exact ⟨_,(σ 0).property⟩; exact b)
  obtain ⟨z,n,l⟩ := bound_write R P m σ p.bound
  exact (read R A P eq u p h n σ (fun i t => l i (Formula.free_lt t)) η).mp (v z n)

end R5NewClock.Proof.Six
