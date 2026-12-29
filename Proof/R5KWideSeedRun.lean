import R5KWideSeedPath

/-! 每次给一个自然数，保留不超过此数的最大实际子式。 -/
set_option autoImplicit false
namespace R5KWideSeed
open BTBMS BTBMS.Scan BTBMS.Closure QB.History.Phys
open R5TRExtraComplete (globalWO)
variable {E F : Forest} {p q : List ℕ} {i n : ℕ}

def child (E : Forest) (i : ℕ) := (expand E i).getD E

def peak (E : Forest) (n : ℕ) :=
  (List.range n).foldl (fun F i => max F (child E (i+1))) (child E 0)

theorem peak_succ (E : Forest) (n : ℕ) : peak E (n+1) = max (peak E n) (child E (n+1)) := by
  simp [peak,List.range_succ]

theorem child_spec (s : IsStd E) (i : ℕ) : expand E i = some (child E i) := by
  obtain ⟨U,e⟩ := Option.isSome_iff_exists.mp (Option.isSome_iff_ne_none.mpr
    (inL_expand_ne_none (std_inL s) i))
  rw [child,e]; rfl

theorem peak_spec (s : IsStd E) (n : ℕ) : ∃ i ≤ n, expand E i = some (peak E n) := by
  induction n with
  | zero => exact ⟨0,le_rfl,child_spec s 0⟩
  | succ n ih =>
    rw [peak_succ]
    rcases max_choice (peak E n) (child E (n+1)) with h|h <;> rw [h]
    · obtain ⟨i,l,e⟩ := ih
      exact ⟨i,l.trans (Nat.le_succ _),e⟩
    exact ⟨_,le_rfl,child_spec s _⟩

theorem peak_max (l : i ≤ n) : child E i ≤ peak E n := by
  induction n with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero l; exact le_rfl
  | succ n ih =>
    rw [peak_succ]
    rcases l.eq_or_lt with e|h
    · exact e ▸ le_max_right ..
    exact (ih (Nat.lt_succ_iff.mp h)).trans (le_max_left ..)

theorem peak_std (s : IsStd E) (n : ℕ) : IsStd (peak E n) := by
  obtain ⟨_,_,h⟩ := peak_spec s n
  exact .expand _ s h

theorem peak_lt (s : IsStd E) (k : E ≠ Tree.empty) (n : ℕ) : peak E n < E := by
  obtain ⟨_,_,h⟩ := peak_spec s n
  exact expand_lt k (std_inL s).1 (std_inL s).2.1 h

theorem peak_cover (s : IsStd E) (t : IsStd F) (l : F < E) (b : mu F + 1 ≤ n) : F ≤ peak E n := by
  obtain ⟨i,h,U,e,k⟩ := cover s t l
  cases Option.some.inj (e.symm.trans (child_spec s i))
  exact k.trans (peak_max (h.trans b))

def play (E : Forest) (p : List ℕ) : Option Forest :=
  p.foldlM (fun F n => if F = Tree.empty then none else some (peak F n)) E

theorem snoc (e : play E p = some F) (n : ℕ) :
    play E (p ++ [n]) = if F = Tree.empty then none else some (peak F n) := by
  unfold play at *
  rw [List.foldlM_append,e]
  by_cases h : F = Tree.empty <;> simp [h]

theorem realize (s : IsStd E) (h : play E p = some F) : IsStd F ∧
    ∃ q, List.Forall₂ (· ≤ ·) q p ∧ follow E q = some F := by
  induction p generalizing E with
  | nil => cases h; exact ⟨s,[],.nil,rfl⟩
  | cons n p ih =>
    unfold play at h
    rw [List.foldlM_cons] at h
    split at h
    · contradiction
    obtain ⟨i,l,e⟩ := peak_spec s n
    obtain ⟨t,q,d,r⟩ := ih (peak_std s n) h
    exact ⟨t,i::q,.cons l d,by rw [follow,e]; exact r⟩

variable {X : Type} {r : X → X → Prop} {code : X → ℕ} {x y : X} {h : ℕ → ℕ}

inductive Asks (r : X → X → Prop) (code : X → ℕ) : X → List ℕ → Prop where
  | first {x : X} {n : ℕ} : code x ≤ n → Asks r code x [n]
  | more {x y : X} {p : List ℕ} {n : ℕ} : Asks r code x p → r y x → code y ≤ n →
      Asks r code y (p ++ [n])

def Pass (E : Forest) (r : X → X → Prop) (code : X → ℕ) (h : ℕ → ℕ) :=
  ∀ x p, Asks r code x p → ∃ F, play E (p.map h) = some F

theorem Asks.lower (a : Asks r code x p) (s : IsStd E) (u : play E (p.map h) = some F) : F < E := by
  induction a generalizing F with
  | @first x n l =>
    change play E ([] ++ [h n]) = some F at u
    rw [snoc (p := []) (F := E) rfl] at u
    split at u
    · contradiction
    cases u; exact peak_lt s (by assumption) _
  | @more x y p n a b c ih =>
    rw [List.map_append,List.map_singleton] at u
    cases e : play E (p.map h) with
    | none => unfold play at *; rw [List.foldlM_append,e] at u; contradiction
    | some U =>
      rw [snoc e] at u
      split at u
      · contradiction
      cases u; exact (peak_lt (realize s e).1 (by assumption) _).trans (ih e)

variable {z : BTBMS.Std}

theorem enough (f : X → Below z) (m : ∀ a b, r a b → prior z (f a) (f b))
    (b : ∀ a n, code a ≤ n → mu (f a).val.val + 1 ≤ h n) : Pass z.val r code h := by
  have go (x p) (a : Asks r code x p) : ∃ F, play z.val (p.map h) = some F ∧ (f x).val.val ≤ F := by
    induction a with
    | @first x n l =>
      have t : (f x).val.val < z.val := (f x).property
      have e : z.val ≠ Tree.empty := fun w => (t.trans_eq w).not_ge (empty_le_forest _)
      exact ⟨peak z.val (h n),by simp [play,e],peak_cover z.property (f x).val.property t (b _ _ l)⟩
    | @more x y p n _ u v ih =>
      obtain ⟨F,a,d⟩ := ih
      have t := lt_of_lt_of_le (show (f y).val.val < (f x).val.val from m _ _ u) d
      have e : F ≠ Tree.empty := fun w => (t.trans_eq w).not_ge (empty_le_forest _)
      exact ⟨peak F (h n),by rw [List.map_append,List.map_singleton,snoc a,if_neg e],
        peak_cover (realize z.property a).1 (f y).val.property t (b _ _ v)⟩
  exact fun x p a => (go x p a).imp (fun _ t => t.1)

def Land (z : BTBMS.Std) (r : X → X → Prop) (code : X → ℕ) (h : ℕ → ℕ)
    (x : X) (a : Below z) := ∃ p, Asks r code x p ∧ play z.val (p.map h) = some a.val.val

theorem Pass.embedding [IsWellOrder X r] (a : Pass z.val r code h) :
    ∃ f : r ↪r prior z, (∀ x, Land z r code h x (f x)) ∧
      ∀ x y, r y x → ∀ n, code y ≤ n → ∃ i ≤ h n, ∃ U,
        expand (f x).val.val i = some U ∧ U < (f x).val.val ∧ ∃ p, Path U (f y).val.val p := by
  letI := globalWO
  have non (x : X) : {b : Below z | Land z r code h x b}.Nonempty := by
    have d : Asks r code x [code x] := .first le_rfl
    obtain ⟨F,e⟩ := a x _ d
    exact ⟨⟨⟨F,(realize z.property e).1⟩,d.lower z.property e⟩,_,d,e⟩
  have wf : WellFounded (prior z) := (inferInstance : IsWellOrder _ (prior z)).wf
  choose f mem least using fun x => wf.has_min _ (non x)
  have step (x y) (t : r y x) (n) (l : code y ≤ n) :
      let E := (f x).val.val
      (f y).val.val ≤ peak E (h n) ∧ peak E (h n) < E := by
    obtain ⟨p,d,e⟩ := mem x
    obtain ⟨F,g⟩ := a _ _ (d.more t l)
    rw [List.map_append,List.map_singleton,snoc e] at g
    split at g
    · contradiction
    cases g
    have u := peak_lt (f x).val.property (by assumption) (h n)
    let v : Below z := ⟨⟨_,peak_std (f x).val.property (h n)⟩,u.trans (f x).property⟩
    have slot : Land z r code h y v := ⟨_,d.more t l,by
      rw [List.map_append,List.map_singleton,snoc e,if_neg (by assumption)]⟩
    exact ⟨not_lt.mp (least y v slot),u⟩
  have inc (x y) (l : r x y) : prior z (f x) (f y) := by
    obtain ⟨u,v⟩ := step y x l _ le_rfl
    exact u.trans_lt v
  refine ⟨RelEmbedding.ofMonotone f inc,mem,?_⟩
  intro x y l n k
  obtain ⟨u,v⟩ := step x y l n k
  obtain ⟨i,w,b⟩ := peak_spec (f x).val.property (h n)
  exact ⟨i,w,_,b,v,locate ⟨_,peak_std (f x).val.property (h n)⟩ (f y).val u⟩

#print axioms Pass.embedding
#print axioms enough
#print axioms realize
end R5KWideSeed
