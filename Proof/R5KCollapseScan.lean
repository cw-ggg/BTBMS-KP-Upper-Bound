import R5KCollapseSeam

/-! The raw two-cursor scan in `expand`, without normalizing the shell. -/
set_option autoImplicit false
namespace R5KCollapse
open BTBMS QB QB.History QB.History.Phys Price
variable {T U : Tape} {a b c d i j n k : ℕ} {p q : Price} {L A V : Line}

private theorem cursor_bounds (S Q : List Key) (m : Key) (g : S.Pairwise (· ≤ ·))
    (cap : ∀ y ∈ Q, y ≤ m) (last : Q.getLast? = some m) :
    (∀ x ∈ S.take (Scan.cursor S Q), x ≤ m) ∧
    (∀ x ∈ S.drop (Scan.cursor S Q), m ≤ x) := by
  induction S, Q using Scan.cursor.induct with
  | case1 => simp
  | case2 => contradiction
  | case3 x xs y ys h ih =>
    rw [Scan.cursor,if_pos h,List.take_succ_cons,List.drop_succ_cons]
    obtain ⟨a,b⟩ := ih (List.pairwise_cons.mp g).2 cap last
    exact ⟨by simpa using And.intro (h.le.trans (cap y List.mem_cons_self)) a,b⟩
  | case4 xs x ys _ ih =>
    rw [Scan.cursor,if_neg (lt_irrefl _),if_pos rfl,List.take_succ_cons,List.drop_succ_cons]
    have ⟨a,b⟩ := List.pairwise_cons.mp g
    cases ys with
    | nil =>
      simp at last; subst x
      simpa [Scan.cursor_nil_right] using a
    | cons y ys =>
      obtain ⟨u,v⟩ := ih b (fun z hz => cap _ (List.mem_cons_of_mem _ hz)) last
      exact ⟨by simpa using And.intro (cap x List.mem_cons_self) u,v⟩
  | case5 x xs y ys h ne ih =>
    rw [Scan.cursor,if_neg h,if_neg ne]
    cases ys with
    | nil =>
      simp at last; subst y
      rw [Scan.cursor_nil_right,List.drop_zero]
      refine ⟨by simp,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|k
      · exact le_of_not_gt h
      exact (le_of_not_gt h).trans ((List.pairwise_cons.mp g).1 z k)
    | cons y ys => exact ih g (fun z hz => cap _ (List.mem_cons_of_mem _ hz)) last

def printLine (i : ℕ) (L : Line) : Column := L.map fun h => (h.1,height i h.2.word)

def keys (L : Line) := L.map fun e => key e.2

theorem print_keys (h : ∀ e ∈ L, FitsAt i e.2) :
    (printLine i L).map (fun x => relKey i x.2) = keys L := by
  rw [printLine,List.map_map]
  exact List.map_congr_left fun _ e => keyOf (h _ e)

def unused (L A : Line) := L.drop (Scan.cursor (keys L) (keys A))

theorem scan_eq (s : ∀ e ∈ L, FitsAt c e.2) (t : ∀ e ∈ A, FitsAt j e.2) :
    (printLine c L).drop (rootAppendingStart (printLine c L) c (control (printLine j A) c) j) =
      printLine c (unused L A) := by
  rw [rootAppendingStart,QB.History.Phys.control,List.dropLast_concat, print_keys s,print_keys t,
    Scan.cursor_eq_scanCount,unused,printLine,printLine,List.map_drop]

theorem unused_bounds (g : RowOK T c L) (cap : ∀ e ∈ A, e.2 ≤ p) :
    let V := unused L (A ++ [(c,p)])
    (∀ e ∈ L, p < e.2 → e ∈ V) ∧ ∀ e ∈ V, p ≤ e.2 := by
  let Q := A ++ [(c,p)]
  let t := Scan.cursor (keys L) (keys Q)
  have a : (keys L).Pairwise (· ≤ ·) := List.Pairwise.map _ (fun _ _ h => h.1) g.chain
  have b : ∀ x ∈ keys Q, x ≤ key p := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hv with h|h
    · exact cap _ h
    simp at h; subst v; exact le_rfl
  obtain ⟨h,k⟩ := cursor_bounds _ _ _ a b (by simp [keys,Q])
  change (∀ e ∈ L, p < e.2 → e ∈ L.drop t) ∧ ∀ e ∈ L.drop t, p ≤ e.2
  constructor
  · intro e he l
    rw [← L.take_append_drop t] at he
    rcases List.mem_append.mp he with u|u
    · exact (l.not_ge (h (key e.2) (by rw [keys,← List.map_take]; exact List.mem_map_of_mem u))).elim
    exact u
  · intro e he
    exact k (key e.2) (by rw [keys,← List.map_drop]; exact List.mem_map_of_mem he)

end R5KCollapse
