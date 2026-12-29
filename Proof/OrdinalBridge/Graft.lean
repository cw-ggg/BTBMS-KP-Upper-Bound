import TR.Tail
import IBLPShift.Peak

namespace OrdinalBridge.Graft
open IBLP IBLP.Shift IBLP.Shift.TR IBLP.WF030

def graft (X Y : Diagram) := after X ++ Y.map (pushLine (fun i => X.length + 1 + i))

def many (X Y : Diagram) : Nat → Diagram
  | 0 => X
  | n+1 => graft (many X Y n) Y

variable {X Y : Diagram}

@[simp] theorem graft_nil (X : Diagram) : graft X [] = after X := by simp [graft]

theorem graft_len (X Y : Diagram) : (graft X Y).length = X.length + 1 + Y.length := by
  simp only [graft, after, List.length_append, List.length_singleton, List.length_map]

theorem graft_ne (X Y : Diagram) : graft X Y ≠ [] := by
  apply List.ne_nil_of_length_pos
  rw [graft_len]
  omega

theorem after_prefix (X Y : Diagram) : after X <+: graft X Y := List.prefix_append _ _

theorem graft_prefix (X Y : Diagram) : X <+: graft X Y :=
  (List.prefix_append _ _).trans (after_prefix X Y)

theorem many_prefix (X Y : Diagram) (n : Nat) : many X Y n <+: many X Y (n+1) :=
  graft_prefix _ _

theorem many_inc (X Y : Diagram) {n m : Nat} (h : n ≤ m) : many X Y n <+: many X Y m := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (many_prefix ..)

theorem many_len (X Y : Diagram) (n : Nat) :
    (many X Y n).length = X.length + n * (1 + Y.length) := by
  induction n with
  | zero => simp [many]
  | succ n ih => rw [many, graft_len, ih, Nat.succ_mul]; omega

theorem many_ne (nx : X ≠ []) (Y : Diagram) (n : Nat) : many X Y n ≠ [] := by
  cases n with
  | zero => exact nx
  | succ => exact graft_ne _ _

theorem many_nil (X : Diagram) (n : Nat) : many X [] n = climb X n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [many, graft_nil, ih, climb]

theorem graft_drop (X : Diagram) (ny : Y ≠ []) : (graft X Y).dropLast = graft X Y.dropLast := by
  rw [graft, graft, List.dropLast_append_of_ne_nil (by simpa), List.map_dropLast]

theorem graft_active (X : Diagram) (ny : Y ≠ []) :
    active (graft X Y) = pushLine (fun i => X.length + 1 + i) (active Y) := by
  have h := congrArg (graft X) (finish ny)
  rw [← h, graft, List.map_append, List.map_singleton, ← List.append_assoc, lastLine]

theorem graft_pivot (X : Diagram) (ny : Y ≠ []) (py : Path IBLP.D Y) :
    (active (graft X Y)).pivot = X.length + 1 + (active Y).pivot := by
  rw [graft_active X ny]
  have h : Mapped (fun i => X.length + 1 + i) (active Y)
      (pushLine (fun i => X.length + 1 + i) (active Y)) := ⟨rfl, rfl⟩
  exact h.pivot ((sound030.ofPath py).rows.top (List.length_pos_iff.mpr ny))

theorem graft_pos (X : Diagram) (py : Path IBLP.D Y) : 0 < (active (graft X Y)).pivot := by
  by_cases ny : Y = []
  · rw [ny, graft_nil, after, lastLine]
    exact Nat.zero_lt_succ 0
  rw [graft_pivot X ny py]
  omega

/-- The first row added by `graft` is the attachment point for the entire tail. -/
abbrev stem (X : Diagram) : Diagram := [⟨1, [0, 1, X.length+1], []⟩]

theorem stem_ne (X : Diagram) : stem X ≠ [] := List.cons_ne_nil _ _

def root (X : Diagram) (r : Rows (after X)) : Link := socket X (stem X) r (stem_ne X)

theorem root_addr (r : Rows (after X)) : (root X r).addr = fun i => X.length + 1 + i := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    rw [Link.succ]
    change (after X).length + (i+1) = _
    simp [after]

theorem graft_eq_join (r : Rows (after X)) (Y : Diagram) : graft X Y = (root X r).join Y := by
  rw [Link.join, Link.ren, root_addr]
  rfl

/-- Each shifted copy keeps addresses 0 and 1 of the stem fixed. -/
theorem series_many (nx : X ≠ []) (r : Rows (after X)) (Y : Diagram) (n : Nat) :
    series X (stem X ++ Y.map (root X r).ren) n = many X Y n := by
  have pos := List.length_pos_iff.mpr nx
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [series, ih, many, graft, after, List.append_assoc]
    congr 1
    rw [root, lifted_tile r (stem_ne X) Y n, many_len]
    have addr : (fun i : Nat => if i = 0 then X.length + 1 + n * (1 + Y.length)
        else X.length + 1 + n * (1 + Y.length) + i) =
        (fun i => X.length + n * (1 + Y.length) + 1 + i) := by
      funext i
      split <;> omega
    simp only [List.length_singleton, addr, pushLine,
      List.map_cons, List.map_nil, slide, if_pos (show 0 < X.length+1 by omega),
      if_pos (show 1 < X.length+1 by omega), if_neg (Nat.lt_irrefl _)]
    rw [show X.length + 1 + n * (1 + Y.length) = X.length + n * (1 + Y.length) + 1 by omega]

theorem graft_pos_step (py : Path IBLP.D Y) (joint : Path IBLP.D (graft X Y))
    (cut : 0 < (active Y).pivot) (i : Nat) : op (graft X Y) i = graft X (op Y i) := by
  have r := rows_prefix (after_prefix X Y) (sound030.ofPath joint).rows
  rw [graft_eq_join r, graft_eq_join r]
  exact pos_tail _ py cut i

theorem graft_step {X Y : Diagram} (nx : X ≠ []) (ny : Y ≠ []) (py : Path IBLP.D Y)
    (joint : Path IBLP.D (graft X Y)) (n : Nat) :
    op (graft X Y) (n+2) = if (active Y).pivot = 0 then many X Y.dropLast (n+2)
      else graft X (op Y (n+2)) := by
  split
  · rename_i cut
    have r := rows_prefix (after_prefix X Y) (sound030.ofPath joint).rows
    rw [graft_eq_join r] at joint ⊢
    exact (flat_cases r (stem_ne X) py ny cut joint n).trans (series_many nx r _ _)
  · rename_i cut
    exact graft_pos_step py joint (Nat.pos_of_ne_zero cut) _

theorem many_path (nx : X ≠ []) (ny : Y ≠ []) (py : Path IBLP.D Y)
    (joint : Path IBLP.D (graft X Y)) (cut : (active Y).pivot = 0) (n : Nat) :
    Path IBLP.D (many X Y.dropLast n) := by
  have p := joint.next (n+2) ((sound030.ofPath joint).always _)
  rw [graft_step nx ny py joint, if_pos cut] at p
  exact p.trans (Path.ofPrefix (many_inc _ _ (Nat.le_add_right n 2)))

#print axioms graft_nil
#print axioms graft_pos
#print axioms many_prefix
#print axioms graft_eq_join
#print axioms series_many
#print axioms graft_step
#print axioms many_path
end OrdinalBridge.Graft
