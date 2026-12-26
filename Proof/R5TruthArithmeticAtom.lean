import R5TruthArithmeticHead
set_option autoImplicit false
namespace R5TruthArithmetic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth Formula
open R5AdmissibleModel R5AdmissibleSemantics R5UpperTruth OrdinalBridge
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} (A : R5UpperTruth.Frame L)

/-- 给 HC 留出 0 号变量，所有原变量加一。仅用于纯隶属矩阵。 -/
noncomputable def scope : Formula → Formula
  | .eq i j => .eq (i+1) (j+1)
  | .rel _ i j => bel (i+1) (j+1)
  | .neg p => .neg (scope p)
  | .and p q => .and (scope p) (scope q)
  | .ex i p => bounded (i+1) 0 (scope p)
  | .mem _ _ | .exSet _ _ => .eq 0 0

theorem scope_matrix {p : Formula} (m : Matrix false p) : Matrix false (scope p) := by
  induction m with
  | eq => exact .eq _ _
  | mem => exact .mem _ _
  | neg _ ih => exact .neg ih
  | both _ _ ih jh => exact .both ih jh
  | exists' _ _ _ ih => exact .bd _ _ (Nat.succ_ne_zero _) ih
  | bd _ _ _ _ ih => exact .bd _ _ (Nat.succ_ne_zero _) (.both (.mem _ _) ih)

def old (x : Old L.source) : A.C :=
  ⟨x.val,A.trans _ (headC A).property _ (show Mem (inL V) x.val A.Z.val by
    rw [A.hc]; exact x.property)⟩

theorem old_mem (x : A.C) : Mem (carrier A) x (headC A) ↔ ∃a, old A a=x := by
  change Mem (inL V) x.val A.Z.val ↔ _
  rw [A.hc]
  constructor
  · intro m; exact ⟨⟨x.val,m⟩,rfl⟩
  rintro ⟨a,rfl⟩; exact a.property

theorem old_eq (a b : Old L.source) : old A a=old A b ↔ a=b :=
  ⟨fun e => Subtype.ext (congrArg (fun z : A.C => z.val) e),congrArg (old A)⟩

variable {σ : ℕ → A.C} {ρ : ℕ → Old L.source}

def ReadsOld (p : Formula) := ∀ (σ : ℕ → A.C) (ρ : ℕ → Old L.source), σ 0=headC A →
  (∀ i, p.free false i → σ (i+1)=old A (ρ i)) →
  (EdgeCode.Sat (carrier A) (scope p) σ ↔ EdgeCode.Sat (part L.source) p ρ)

theorem scope_exists {p : Formula} (i : ℕ) (h : ReadsOld A p) : ReadsOld A (.ex i p) := by
  intro σ ρ z fit
  have step (x) := h (update σ (i+1) (old A x)) (update ρ i x)
    (by rw [update_of_ne (Nat.zero_ne_add_one i),z]) (by
      intro j f
      by_cases e : j=i
      · subst j; simp
      rw [update_of_ne (by omega : j+1≠i+1),update_of_ne e]
      exact fit _ ⟨fun _ => e,f⟩)
  simp only [EdgeCode.Sat,scope,bounded,Real,bel,update_self,update_of_ne (Nat.zero_ne_add_one i),z]
  constructor
  · rintro ⟨x,m,u⟩
    obtain ⟨x,rfl⟩ := (old_mem A x).mp m
    exact ⟨x,(step x).mp u⟩
  rintro ⟨x,u⟩
  exact ⟨_,(old_mem A _).mpr ⟨x,rfl⟩,(step x).mpr u⟩

theorem scope_mem (i j : ℕ) : ReadsOld A (bel i j) := by
  intro σ ρ _ fit
  change Mem (carrier A) (σ (i+1)) (σ (j+1)) ↔ _
  rw [fit _ ⟨rfl,.inl rfl⟩,fit _ ⟨rfl,.inr rfl⟩]
  rfl

theorem scope_both {p q : Formula} (a : ReadsOld A p) (b : ReadsOld A q) : ReadsOld A (.and p q) :=
  fun σ ρ z fit => and_congr (a σ ρ z fun i h => fit i (.inl h)) (b σ ρ z fun i h => fit i (.inr h))

theorem scope_real {p : Formula} (m : Matrix false p) : ReadsOld A p := by
  induction m with
  | eq i j =>
    intro σ ρ _ fit
    change σ (i+1)=σ (j+1) ↔ ρ i=ρ j
    rw [fit _ ⟨rfl,.inl rfl⟩,fit _ ⟨rfl,.inr rfl⟩,old_eq]
  | mem => exact scope_mem A _ _
  | neg _ ih => exact fun σ ρ z fit => not_congr (ih σ ρ z fit)
  | both _ _ ih jh => exact scope_both A ih jh
  | exists' _ _ _ ih => exact scope_exists A _ ih
  | bd _ _ _ _ ih => exact scope_exists A _ (scope_both A (scope_mem A _ _) ih)

abbrev numC (x : N L) := old A (OldInduction.old L.original x)

theorem numC_eq (x y : N L) : numC A x=numC A y ↔ x=y :=
  ⟨fun e => Subtype.ext (congrArg (fun z : A.C => z.val) e),congrArg (numC A)⟩

theorem numC_iff (x : A.C) : Mem (carrier A) x (omegaC A) ↔ ∃a, numC A a=x := by
  constructor
  · intro m; exact ⟨⟨x.val,m⟩,rfl⟩
  rintro ⟨a,rfl⟩; exact a.property

/-- 外部固定程序号，两个数实参在任意内部数域中。 -/
def atom (k x y : ℕ) := scope ((BareRun.formula k).form 2 x y)

theorem atom_matrix (k x y : ℕ) : Matrix false (atom k x y) :=
  scope_matrix ((BareRun.formula k).small _ _ _)

theorem atom_real (k x y : ℕ) (a b : N L) (z : σ 0=headC A) (w : σ 3=omegaC A)
    (hx : σ (x+1)=numC A a) (hy : σ (y+1)=numC A b) :
    EdgeCode.Sat (carrier A) (atom k x y) σ ↔ test L k a b := by
  classical
  let C := BareRun.formula k
  let W := NatPlus.wObj L.original
  let ρ (i : ℕ) := if h : ∃u, old A u = σ (i+1) then h.choose else W
  have e (i : ℕ) (u) (p : σ (i+1)=old A u) : ρ i=u := by
    have h : ∃u, old A u = σ (i+1) := ⟨_,p.symm⟩
    simp only [ρ,dif_pos h]
    exact (old_eq A _ _).mp (h.choose_spec.trans p)
  have hw : σ (2+1)=old A W := w.trans (Subtype.ext L.original_omega.symm)
  have g := e _ _ hw
  have i := e _ _ hx
  have j := e _ _ hy
  unfold atom
  rw [scope_real A (C.small _ _ _) σ ρ z (by
    intro l f
    rcases C.slots _ _ _ l f with rfl|rfl|rfl
    · rwa [g]
    · rwa [i]
    rwa [j]),EdgeCode.Sat,C.read,g,i,j]
  rfl
end
end R5TruthArithmetic
