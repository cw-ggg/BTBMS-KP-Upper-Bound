import Refutation.Obstruction

/-! 可执行的一阶语义树。只展开否定正规形的一阶式。每步加入一个新公理，
并对旧义务作一次公平展开。分支的数名可指同一对象。 -/
set_option autoImplicit false
namespace R5NewLogic
inductive Form where
  | pos (r : ℕ) (xs : List ℕ)
  | neg (r : ℕ) (xs : List ℕ)
  | and (p q : Form)
  | or (p q : Form)
  | all (p : Form)
  | ex (p : Form)

abbrev Relations (D : Type) := ℕ → List D → Prop

def args {D : Type} (d : D) (a : List D) (xs : List ℕ) := xs.map fun i => a.getD i d

def Form.holds {D : Type} (R : Relations D) (d : D) (a : List D) : Form → Prop
  | .pos r xs => R r (args d a xs)
  | .neg r xs => ¬ R r (args d a xs)
  | .and p q => p.holds R d a ∧ q.holds R d a
  | .or p q => p.holds R d a ∨ q.holds R d a
  | .all p => ∀ x, p.holds R d (x :: a)
  | .ex p => ∃ x, p.holds R d (x :: a)

abbrev Item := Form × List ℕ
abbrev Branch := List Item
abbrev Theory := ℕ → Form

namespace Search

def apart : Item → Item → Bool
  | (.pos r xs,a), (.neg s ys,b) => !(decide (r = s ∧ args 0 a xs = args 0 b ys))
  | _, _ => true

def clean (B : Branch) := B.all fun x => B.all fun y => apart x y

def index (k : ℕ) := k.unpair.1.unpair.1
def value (k : ℕ) := k.unpair.1.unpair.2

def expand (k : ℕ) (b : Bool) : Option Item → Branch
  | some (.and p q,a) => [(p,a),(q,a)]
  | some (.or p q,a) => [(if b then p else q,a)]
  | some (.all p,a) => [(p,value k :: a)]
  | some (.ex p,a) => [(p,(k+1) :: a)]
  | _ => []

def next (T : Theory) (k : ℕ) (B : Branch) (b : Bool) : Branch :=
  B ++ (T k,[]) :: expand k b B[index k]?

def tree (T : Theory) : ℕ → ℕ → Branch → Bool
  | 0, _, B => clean B
  | n+1, k, B => clean B && (tree T n (k+1) (next T k B true) ||
    tree T n (k+1) (next T k B false))

/-- 深度 d+1 恰好使用第 0 到第 d 条公理。 -/
def refuted (T : Theory) (d : ℕ) := !(tree T (d+1) 0 [])

def first (T : Theory) (h : ∃ d, refuted T d = true) := Nat.find h

variable {D : Type} {R : Relations D} {T : Theory} {B : Branch} {k : ℕ}

def Realizes (R : Relations D) (v : ℕ → D) (B : Branch) : Prop :=
  ∀ x ∈ B, x.1.holds R (v 0) (x.2.map v)

def Bound (k : ℕ) (B : Branch) : Prop := ∀ x ∈ B, ∀ i ∈ x.2, i ≤ k

theorem mapped (v : ℕ → D) (a xs : List ℕ) :
    args (v 0) (a.map v) xs = (args 0 a xs).map v := by
  simp only [args,List.map_map,Function.comp_def,List.getD_map]

theorem clean_of {v : ℕ → D} (h : Realizes R v B) : clean B = true := by
  simp only [clean,List.all_eq_true]
  rintro ⟨p,a⟩ l ⟨q,b⟩ m
  have u := h _ l
  have w := h _ m
  cases p <;> cases q <;> try rfl
  simp only [Form.holds,mapped] at u w
  simp only [apart,Bool.not_eq_true',decide_eq_false_iff_not]
  rintro ⟨rfl,e⟩
  rw [e] at u
  exact w u

theorem bound_next (t : Bound k B) (T : Theory) (b : Bool) : Bound (k+1) (next T k B b) := by
  intro x l i hi
  rcases List.mem_append.mp l with m | m
  · exact Nat.le_succ_of_le (t x m i hi)
  rcases List.mem_cons.mp m with rfl | m
  · cases hi
  cases e : B[index k]? with
  | none => rw [e] at m; cases m
  | some y =>
    have a := t y (List.mem_of_getElem? e)
    have g := (Nat.unpair_right_le k.unpair.1).trans (Nat.unpair_left_le k)
    change value k ≤ k at g
    rw [e] at m
    obtain ⟨p,s⟩ := y
    cases p <;> simp only [expand,List.mem_cons,List.not_mem_nil,or_false] at m
    all_goals first | contradiction | (rcases m with rfl|rfl)
    all_goals try simp only [List.mem_cons] at hi
    all_goals first | exact Nat.le_succ_of_le (a i hi) | (rcases hi with rfl|h; omega; exact Nat.le_succ_of_le (a i h))

theorem realizes_next {v : ℕ → D} (t : Bound k B) (h : Realizes R v B)
    (u : (T k).holds R (v 0) []) : ∃ b w, w 0 = v 0 ∧ Realizes R w (next T k B b) := by
  have go (b : Bool) (w : ℕ → D) (agree : ∀ i, i ≤ k → w i = v i)
      (a : Realizes R w (expand k b B[index k]?)) : Realizes R w (next T k B b) := by
    intro x hx
    rcases List.mem_append.mp hx with l|l
    · rw [agree 0 (Nat.zero_le _),List.map_congr_left (fun i hi => agree i (t x l i hi))]
      exact h x l
    rcases List.mem_cons.mp l with rfl|l
    · rw [agree 0 (Nat.zero_le _)]
      exact u
    exact a x l
  have same (b : Bool) := go b v (fun _ _ => rfl)
  cases e : B[index k]? with
  | none => exact ⟨true,v,rfl,same true (by rw [e]; intro x l; cases l)⟩
  | some x =>
    have l := List.mem_of_getElem? e
    have a := h x l
    obtain ⟨p,s⟩ := x
    cases p with
    | pos | neg => exact ⟨true,v,rfl,same true (by rw [e]; intro x m; cases m)⟩
    | and p q =>
      refine ⟨true,v,rfl,same true ?_⟩
      rw [e]
      intro x m
      simp only [expand,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact a.1
      exact a.2
    | or p q =>
      rcases a with a|a
      · refine ⟨true,v,rfl,same true ?_⟩
        rw [e]; intro x m; rw [List.mem_singleton.mp m]; exact a
      refine ⟨false,v,rfl,same false ?_⟩
      rw [e]; intro x m; rw [List.mem_singleton.mp m]; exact a
    | all p =>
      refine ⟨true,v,rfl,same true ?_⟩
      rw [e]; intro x m; rw [List.mem_singleton.mp m]; exact a (v (value k))
    | ex p =>
      obtain ⟨z,g⟩ := a
      let w := Function.update v (k+1) z
      have eq (i : ℕ) (j : i ≤ k) : w i = v i := Function.update_of_ne (by omega) _ _
      refine ⟨true,w,eq 0 (Nat.zero_le _),go true w eq ?_⟩
      rw [e]; intro x m; rw [List.mem_singleton.mp m]
      change p.holds R (w 0) (w (k+1) :: s.map w)
      rw [eq 0 (Nat.zero_le _),List.map_congr_left (fun i hi => eq i (t _ l i hi))]
      simpa only [w,Function.update_self] using g

theorem survives {v : ℕ → D} {n : ℕ} (t : Bound k B) (h : Realizes R v B)
    (u : ∀ i, k ≤ i → i < k+n → (T i).holds R (v 0) []) : tree T n k B = true := by
  induction n generalizing B k v with
  | zero => exact clean_of h
  | succ n ih =>
    obtain ⟨b,w,e,m⟩ := realizes_next t h (u k le_rfl (by omega))
    have j := ih (bound_next t T b) m (by intro i a c; rw [e]; exact u i (by omega) (by omega))
    rw [tree,clean_of h,Bool.true_and,Bool.or_eq_true]
    cases b
    · exact .inr j
    exact .inl j

theorem sound {d : ℕ} (a : refuted T d = true) (R : Relations D) (x : D)
    (h : ∀ i, i ≤ d → (T i).holds R x []) : False := by
  have m := survives (v:=fun _ => x) (n:=d+1) (k:=0) (B:=[]) (R:=R) (T:=T)
    (by intro y l; cases l) (by intro y l; cases l) (fun i _ l => h i (by omega))
  simp [refuted,m] at a
end Search
end R5NewLogic
