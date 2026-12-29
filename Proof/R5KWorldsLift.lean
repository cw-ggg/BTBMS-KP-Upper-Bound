import R5KWorldsEndpoint
import R5KWorldsExample

/-! Explicit inclusion of the numerical calculus in open proofs. -/
set_option autoImplicit false
namespace R5KWorlds.NumF
open R5KTriple R5KCollapse OmegaY.PTO.Gap
variable {n L : ℕ} {P : Route n} {q : Price} {Γ : Context}

def Fits (L : ℕ) (Γ : Context) := ∀ {s a}, (s,a) ∈ Γ → a.depth ≤ L

theorem Fits.add (g : Fits L Γ) (s : Bool) {a} (h : a.depth ≤ L) : Fits L (insert (s,a) Γ) := by
  intro b t i
  rcases Set.mem_insert_iff.mp i with e|e
  · cases e; exact h
  exact g e

theorem moved_eq (g : Fits L Γ) (fee : Fee L q) (f : P.Name → P.Name) :
    (book P).moved (value P q) Γ f = Γ := by
  ext ⟨s,t⟩
  constructor
  · rintro ⟨a,u,_,e⟩
    change t = a at e
    rwa [e]
  intro j
  exact ⟨t,j,fee.small s (g j),rfl⟩

theorem Tree.lift (h : Tree L q Γ) (fee : Fee L q) (g : Fits L Γ) (w : World P) :
    (book P).Proof w (value P q) Γ := by
  induction h generalizing w with
  | clash x y => exact .clash x y (hi _ _) (sign _)
  | test x no =>
    apply Syntax.Proof.falseTest x (hi _ _)
    intro v f p
    exact congrArg Head.test (propext (iff_false_intro no))
  | truth x yes h =>
    apply Syntax.Proof.trueTest x (fee.budget h) (h.1.cap (g x))
    intro v f p
    exact congrArg Head.test (propext (iff_true_intro yes))
  | imp i x y =>
    exact .imp i x y (hi _ _) (child _ (Nat.lt_succ_of_le (le_max_left ..)))
      (child _ (Nat.lt_succ_of_le (le_max_right ..))) (fun _ => rfl)
  | all i x y d => exact .all x y (hi _ _) (child _ (Nat.lt_succ_of_le d)) (fun _ _ _ => ⟨_,rfl,i,rfl⟩)
  | @cut q Γ a r d e _ _ left right =>
    apply Syntax.Proof.cut (B := book P) (t := a) (fee.budget e) (Finset.empty_subset _) ⟨_,.nil⟩ (e.1.small false d)
    intro v f _ b
    rw [moved_eq g fee]
    cases b
    · exact right e.1 (Fits.add g _ d) v
    exact left e.1 (Fits.add g _ d) v
  | @negImp q Γ a b r x j _ ih =>
    apply Syntax.Proof.negImp (a := a) (u := b) x (fee.budget j) (j.1.cap (g x)) (fun _ => rfl)
    intro v f _
    rw [moved_eq g fee]
    have d : max a.depth b.depth + 1 ≤ L := g x
    exact ih j.1 (Fits.add (Fits.add g _ (by omega)) _ (by omega)) v
  | @negAll q Γ j A r x d e _ ih =>
    apply Syntax.Proof.negAll (acts := fun _ _ a => ∃ i, a = A i) x (fee.budget e)
      (e.1.cap (g x)) (fun _ => rfl)
    rintro v f _ _ ⟨i,rfl⟩
    rw [moved_eq g fee]
    exact ih i e.1 (Fits.add g _ ((d i).trans ((Nat.le_succ _).trans (g x)))) v
  | lower e _ ih => exact .lower (fee.budget e) (ih e.1 g w)

def canonical (P : Route n) : Numerals (book P) where
  tag := id
  view := by intro a; cases a <;> rfl
  empty _ := rfl
  fixed _ _ := rfl
  price _ _ := rfl

theorem included {Q : Declared.Order} (d : Derivation Q) : OpenDerivation Q := by
  obtain ⟨l,k,len,t⟩ := d
  refine ⟨l,k,len,NumF,book _,canonical _,fun i v _ => ?_⟩
  rw [← val_top]
  apply (t i).lift (outer_fee l k)
  intro b a m
  rcases Set.mem_insert_iff.mp m with e|e
  · cases e; exact Nat.zero_le _
  cases Set.mem_singleton_iff.mp e
  exact len

theorem usual_open : OpenDerivation usual := included usual_derivation

#print axioms included
#print axioms usual_open
end R5KWorlds.NumF
