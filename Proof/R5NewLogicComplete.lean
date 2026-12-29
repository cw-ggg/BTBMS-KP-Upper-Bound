import R5NewLogicSearch

/-! 由任意深度均未闭合得到一个可数模型。 -/
set_option autoImplicit false
namespace R5NewLogic.Search
variable {T : Theory} {B : Branch} {k : ℕ}

theorem truncate {m n : ℕ} (l : m ≤ n) (e : tree T n k B = true) : tree T m k B = true := by
  induction m generalizing n k B with
  | zero =>
    cases n with
    | zero => exact e
    | succ n => exact (Bool.and_eq_true _ _).mp e |>.1
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [tree,Bool.and_eq_true,Bool.or_eq_true] at e ⊢
      exact ⟨e.1,e.2.imp (ih (by omega)) (ih (by omega))⟩

def Live (T : Theory) (k : ℕ) (B : Branch) := ∀ n, tree T n k B = true

theorem more (h : Live T k B) : ∃ b, Live T (k+1) (next T k B b) := by
  by_contra e
  have a : ¬Live T (k+1) (next T k B true) := fun t => e ⟨_,t⟩
  have b : ¬Live T (k+1) (next T k B false) := fun t => e ⟨_,t⟩
  obtain ⟨m,u⟩ := not_forall.mp a
  obtain ⟨n,v⟩ := not_forall.mp b
  have d := h (max m n+1)
  simp only [tree,Bool.and_eq_true,Bool.or_eq_true] at d
  exact d.2.elim (fun r => u (truncate (le_max_left ..) r)) (fun r => v (truncate (le_max_right ..) r))

structure Path (T : Theory) where
  atTime : ℕ → Branch
  ok (i) : clean (atTime i) = true
  step (i) : ∃ b, atTime (i+1) = next T i (atTime i) b

theorem path (h : Live T 0 []) : Nonempty (Path T) := by
  let step (i) (x : {B // Live T i B}) : {B // Live T (i+1) B} :=
    ⟨next T i x.val (Classical.choose (more x.property)),Classical.choose_spec (more x.property)⟩
  let f : (i : ℕ) → {B // Live T i B} := Nat.rec ⟨[],h⟩ step
  exact ⟨⟨fun i => (f i).val,fun i => (f i).property 0,
    fun i => ⟨Classical.choose (more (f i).property),rfl⟩⟩⟩

namespace Path
variable (P : Path T)

theorem grows {i j : ℕ} (l : i ≤ j) : List.IsPrefix (P.atTime i) (P.atTime j) := by
  induction l with
  | refl => exact ⟨[],List.append_nil _⟩
  | @step j _ ih =>
    obtain ⟨b,e⟩ := P.step j
    rw [e]
    exact ih.trans (List.prefix_append _ _)

def On (p : Form) (a : List ℕ) := ∃ i, (p,a) ∈ P.atTime i

theorem ax (i) : P.On (T i) [] := by
  refine ⟨i+1,?_⟩
  obtain ⟨b,e⟩ := P.step i
  rw [e]
  exact List.mem_append.mpr (.inr (List.mem_cons_self ..))

theorem fair {p a} (m : P.On p a) (n : ℕ) :
    ∃ k b, value k = n ∧ ∀ y ∈ expand k b (some (p,a)), P.On y.1 y.2 := by
  obtain ⟨i,m⟩ := m
  obtain ⟨j,h,e⟩ := List.mem_iff_getElem.mp m
  let k := Nat.pair (Nat.pair j n) i
  have l := P.grows (Nat.right_le_pair (Nat.pair j n) i)
  have u : (P.atTime k)[index k]? = some (p,a) := by
    rw [show index k = j by simp [index,k]]
    exact List.getElem?_eq_some_iff.mpr ⟨h.trans_le l.length_le,(l.getElem h).symm.trans e⟩
  obtain ⟨b,t⟩ := P.step k
  refine ⟨k,b,by simp [value,k],fun y r => ⟨k+1,?_⟩⟩
  rw [t,next,u]
  exact List.mem_append.mpr (.inr (List.mem_cons.mpr (.inr r)))

def model : Relations ℕ := fun r z => ∃ xs a, P.On (.pos r xs) a ∧ args 0 a xs = z

theorem truth {p a} (m : P.On p a) : p.holds P.model 0 a := by
  induction p generalizing a with
  | pos r xs => exact ⟨xs,a,m,rfl⟩
  | neg r xs =>
    rintro ⟨ys,b,⟨j,n⟩,e⟩
    obtain ⟨i,u⟩ := m
    have g := P.ok (max i j)
    simp only [clean,List.all_eq_true] at g
    have d := g _ ((P.grows (le_max_right ..)).subset n) _ ((P.grows (le_max_left ..)).subset u)
    simp [apart,e] at d
  | and p q left right =>
    obtain ⟨_,_,_,f⟩ := P.fair m 0
    exact ⟨left (f (p,a) (by simp [expand])),right (f (q,a) (by simp [expand]))⟩
  | or p q left right =>
    obtain ⟨_,b,_,f⟩ := P.fair m 0
    cases b
    · exact .inr (right (f (q,a) (by simp [expand])))
    exact .inl (left (f (p,a) (by simp [expand])))
  | all p ih =>
    intro n
    obtain ⟨k,_,e,f⟩ := P.fair m n
    exact ih (f (p,n :: a) (by simp [expand,e]))
  | ex p ih =>
    obtain ⟨k,_,_,f⟩ := P.fair m 0
    exact ⟨k+1,ih (f (p,(k+1) :: a) (by simp [expand]))⟩
end Path

theorem complete (h : ∀ R : Relations ℕ, (∀ i, (T i).holds R 0 []) → False) :
    ∃ d, refuted T d = true := by
  by_contra a
  have b : Live T 0 [] := by
    rintro (_|n)
    · rfl
    by_contra e
    exact a ⟨n,by simp [refuted,e]⟩
  obtain ⟨P⟩ := path b
  exact h P.model fun i => P.truth (P.ax i)

theorem criterion : (∃ d, refuted T d = true) ↔
    ∀ R : Relations ℕ, (∀ i, (T i).holds R 0 []) → False :=
  ⟨fun ⟨_,h⟩ R g => sound h R 0 fun i _ => g i,complete⟩
end R5NewLogic.Search
