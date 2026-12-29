import R5KCollapsePrice

/-! A sufficient condition for greedy exposure, maintained on the emitted rows. -/
set_option autoImplicit false
namespace R5KCollapse
open BTBMS QB QB.History QB.History.Phys Price
abbrev Head := ℕ × Price
abbrev Line := List Head
abbrev Tape := ℕ → Line

inductive Link (T : Tape) (p : Price) : ℕ → ℕ → Prop where
  | one {a b q} : (b,q) ∈ T a → b < a → p ≤ q → Link T p a b
  | more {a b c q} : (b,q) ∈ T a → b < a → p ≤ q → Link T p b c → Link T p a c

variable {T U : Tape} {a b c d i j n : ℕ} {p q : Price} {L : Line}

theorem Link.lt (h : Link T p i j) : j < i := by
  induction h with
  | one _ l => exact l
  | more _ l _ _ ih => exact ih.trans l

theorem Link.trans (h : Link T p a b) (k : Link T p b c) : Link T p a c := by
  induction h with
  | one e l m => exact .more e l m k
  | more e l m _ ih => exact .more e l m (ih k)

theorem Link.weaken (h : Link T p a b) (l : q ≤ p) : Link T q a b := by
  induction h with
  | one e i m => exact .one e i (l.trans m)
  | more e i m _ ih => exact .more e i (l.trans m) ih

theorem Link.start (h : Link T p a b) :
    ∃ v ∈ T a, p ≤ v.2 ∧ (v.1 = b ∨ Link T p v.1 b) := by
  cases h with
  | one e _ m => exact ⟨_,e,m,.inl rfl⟩
  | more e _ m h => exact ⟨_,e,m,.inr h⟩

def Left (T U : Tape) (j : ℕ) := ∀ i, i < j → U i = T i

theorem Left.link (l : Left T U n) (h : Link T p a b) (ha : a < n) : Link U p a b := by
  induction h with
  | one e k m => exact .one (by rwa [l _ ha]) k m
  | more e k m _ ih => exact .more (by rwa [l _ ha]) k m (ih (k.trans ha))

def Chain (T : Tape) (e f : Head) := e.2 ≤ f.2 ∧ Link T e.2 e.1 f.1

def First (i : ℕ) (L : Line) := i = 0 ∨ ∃ p S, L = (i-1,p) :: S

structure RowOK (T : Tape) (i : ℕ) (L : Line) : Prop where
  first : First i L
  early : ∀ e ∈ L, e.1 < i ∧ FitsAt i e.2
  chain : L.Pairwise (Chain T)

def Good (T : Tape) (j : ℕ) := ∀ i, i < j → RowOK T i (T i)

theorem RowOK.change (g : RowOK T i L) (l : Left T U i) : RowOK U i L :=
  ⟨g.first,g.early,g.chain.imp_of_mem fun hx _ e => ⟨e.1,l.link e.2 (g.early _ hx).1⟩⟩

theorem Left.good (l : Left T U n) (g : Good T n) : Good U n := by
  intro i hi
  rw [l i hi]; exact (g i hi).change fun a ha => l a (ha.trans hi)

theorem firstHit (L : Line) (p : Price) (h : ∃ v ∈ L, p ≤ v.2) :
    ∃ A v B, L = A ++ v :: B ∧ (∀ w ∈ A, w.2 < p) ∧ p ≤ v.2 := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    by_cases k : p ≤ a.2
    · exact ⟨[],a,L,rfl,by simp,k⟩
    obtain ⟨A,v,B,rfl,s,l⟩ := ih (by
      obtain ⟨v,hv,t⟩ := h
      rcases List.mem_cons.mp hv with rfl|hv
      · contradiction
      exact ⟨_,hv,t⟩)
    exact ⟨a::A,v,B,rfl,by simpa [not_le.mp k] using s,l⟩

theorem greedy {A B : Line} {v : Head} (g : RowOK T j (T j)) (e : T j = A ++ v :: B)
    (h : Link T p j a) (miss : ∀ w ∈ A, w.2 < p) (t : p ≤ v.2) : v.1 = a ∨ Link T p v.1 a := by
  obtain ⟨w,hw,l,r⟩ := h.start
  rw [e] at hw
  rcases List.mem_append.mp hw with hw|hw
  · exact (l.not_gt (miss w hw)).elim
  rcases List.mem_cons.mp hw with rfl|hw
  · exact r
  have k := (List.pairwise_cons.mp (List.pairwise_append.mp (e ▸ g.chain)).2.1).1 w hw
  have s := k.2.weaken t
  exact .inr (r.elim (fun eq => eq ▸ s) (fun h' => s.trans h'))

end R5KCollapse
