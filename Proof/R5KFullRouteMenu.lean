import R5KFullRoutePlay

/-! Finite horizons may choose incompatible answers. A menu bounds the
possible immediate outputs, independently at each register and request. -/
set_option autoImplicit false
noncomputable section
namespace R5KFullRoute
open R5KLowerRestart R5KLowerRestart.Route R5KLowerRestart.FairRun
open Ordinal OmegaY.PTO.Gap
open scoped Classical

abbrev Cell := Stage × ℕ
abbrev Menu (Q : Declared.Order) := Cell → Row Q → Finset Cell
variable {Q : Declared.Order} {M : Menu Q} {u : Cell} {x : Row Q} {m n : ℕ}

def Answer (M : Menu Q) (u : Cell) (y : Row Q) (A : Cell → Prop) :=
  ∃ v ∈ M u y, Drop u.1 u.2 v.1 v.2 ∧ A v

noncomputable def Accept (M : Menu Q) : ℕ → Row Q → Cell → Prop
  | 0, _, _ => True
  | n+1, x, u => ∀ y, y.val < n+1 → Prior Q y x → Answer M u y (Accept M n y)

def Tests (M : Menu Q) := ∀ n : ℕ, ∀ x : Row Q, x.val < n →
  Answer M (initial,1) x (Accept M n x)

theorem restrict (l : m ≤ n) (h : Accept M n x u) : Accept M m x u := by
  induction m generalizing n x u with
  | zero => trivial
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      intro y b r
      obtain ⟨v,k,t,a⟩ := h y (b.trans_le l) r
      exact ⟨v,k,t,ih (by omega) a⟩

theorem select (h : ∀ n, Answer M u x (Accept M n x)) :
    Answer M u x (fun v => ∀ n, Accept M n x v) := by
  by_contra d
  have fail (v) : ∃ n, v ∈ M u x → Drop u.1 u.2 v.1 v.2 → ¬Accept M n x v := by
    by_contra! k
    exact d ⟨v,(k 0).1,(k 0).2.1,fun n => (k n).2.2⟩
  choose n bad using fail
  obtain ⟨v,p,r,b⟩ := h ((M u x).sup n)
  exact bad v p r (restrict (Finset.le_sup p) b)

theorem Tests.handles (h : Tests M) : Handles Q := by
  let R (x : Row Q) (G : Stage) (i : ℕ) := ∀ n, Accept M n x (G,i)
  refine ⟨R,?_,?_⟩
  · intro x
    have a (n) : Answer M (initial,1) x (Accept M n x) := by
      obtain ⟨v,p,r,k⟩ := h (x.val+1+n) x (by omega)
      exact ⟨v,p,r,restrict (by omega) k⟩
    obtain ⟨v,_,r,k⟩ := select a
    exact ⟨_,_,r,k⟩
  intro x G i t _ y l
  have a (n) : Answer M (G,i) y (Accept M n y) := by
    obtain ⟨v,p,r,k⟩ := t (y.val+n+1) y (by omega) l
    exact ⟨v,p,r,restrict (by omega) k⟩
  obtain ⟨v,_,r,k⟩ := select a
  exact ⟨_,_,r,k⟩

/-- No fixed number of horizons tests the inference. At each chosen
horizon even a single common start response and pure stops suffice. -/
theorem free_start (n : ℕ) : ∃ G i, n ≤ i ∧ Drop initial 1 G i := by
  have wide (n) : n+2 ≤ (route.graph n).width := by
    induction n with
    | zero => exact route.start.width.ge
    | succ n ih => rw [(route.step n).width]; have := (route.step n).lt; omega
  have h : route.pos b n + 1 = (route.graph n).width := route.max_at n
  have k := wide n
  exact ⟨route.graph n,n,le_rfl,delay b (s := 0) (t := n) (Nat.zero_le _) le_rfl (by omega)⟩

theorem finite_tests (Q : Declared.Order) (N : ℕ) : ∃ M : Menu Q,
    (∀ u x y, M u x = M u y) ∧ ∀ n ≤ N, ∀ x : Row Q,
      Answer M (initial,1) x (Accept M n x) := by
  obtain ⟨G,i,l,r⟩ := free_start N
  let M : Menu Q := fun u _ => {(G,i),(u.1,u.2-1)}
  have enough (n j) (p : n ≤ j) (x : Row Q) : Accept M n x (G,j) := by
    induction n generalizing j x with
    | zero => trivial
    | succ n ih =>
      intro y _ _
      exact ⟨(G,j-1),by simp [M],.stop (by dsimp; omega),ih _ (by omega) _⟩
  exact ⟨M,fun _ _ _ => rfl,fun n a x => ⟨(G,i),by simp [M],r,enough _ _ (a.trans l) x⟩⟩

#print axioms Tests.handles
#print axioms finite_tests
end R5KFullRoute
