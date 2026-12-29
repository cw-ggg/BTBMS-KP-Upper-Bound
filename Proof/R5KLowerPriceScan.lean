import R5KLowerPricePrint

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5KLowerPrice.Bridge.Site
open BTBMS R5KLowerRestart.Inner
open QB.History.Phys (rest)
variable {i u v w a b c j k : Nat} {D X : Word} {Q R : Row} (s : Site i u)

def keys (v : Nat) (R : Row) := R.map fun x => relKey v (s.symbol v x.2)

theorem scan_ok (lv : u ≤ v) (lw : u ≤ w) (R Q : Row) :
    R.drop (scanCount (s.keys v R) (s.keys w Q)) = scan R Q := by
  induction R generalizing Q with
  | nil => simp [keys,scan]
  | cons x R ih =>
    induction Q with
    | nil => simp [keys,scanCount,scan]
    | cons y Q sub =>
      rw [show s.keys v (x::R) = relKey v (s.symbol v x.2) :: s.keys v R from rfl,
        show s.keys w (y::Q) = relKey w (s.symbol w y.2) :: s.keys w Q from rfl,
        scanCount,s.compare_sym lv lw,scan]
      rcases lt_trichotomy x.2 y.2 with h|h|h
      · rw [Nat.compare_eq_lt.mpr h,if_pos h]; simpa only [List.drop_succ_cons,keys,List.map_cons] using ih (y::Q)
      · rw [Nat.compare_eq_eq.mpr h,if_neg (by omega),if_pos h]; exact ih _
      rw [Nat.compare_eq_gt.mpr h,if_neg (by omega),if_neg h.ne']; exact sub

theorem key_line (j : Nat) (R : Row) :
    (s.line j R).map (fun x => relKey (u+1+j) x.2) = s.keys (u+1+j) R := by
  simp [line,keys]

theorem rest_ok (hc : c < D.length) (ne : Q ≠ []) :
    rest (s.word D) c (u+1+c) (s.line D.length Q) = s.line c (suffix D c Q) := by
  unfold rest suffix
  rw [s.word_length (by omega)]
  simp only [rootAppendingStart,QB.History.Phys.control,List.dropLast_concat,
    show u+1+c+(D.length-c)=u+1+D.length by omega,s.key_line,List.getD_eq_getElem?_getD]
  rcases Nat.eq_zero_or_pos c with rfl|pos
  · obtain _|⟨x,Q⟩ := Q
    · contradiction
    have h := s.compare_sym (v:=u+1) (w:=u+1+D.length) (by omega) (by omega) 0 x.2
    have e : s.symbol (u+1) 0 = glyph (u+1) 0 := by simp [symbol,num]
    rw [e] at h
    simp only [word,dummy,List.getElem?_cons_zero,Option.getD_some,List.map_cons,List.map_nil,
      keys,scanCount,h,if_true]
    rcases Nat.eq_zero_or_pos x.2 with t|t
    · rw [Nat.compare_eq_eq.mpr t.symm]; simp [line]
    rw [Nat.compare_eq_lt.mpr t]; simp [line]
  rw [s.word_get pos (List.getElem?_eq_getElem hc),List.getElem?_eq_getElem hc,
    Option.getD_some,Option.getD_some,s.key_line,if_neg pos.ne']
  rw [← s.scan_ok (v:=u+1+c) (w:=u+1+D.length) (by omega) (by omega)]
  exact (List.map_drop).symm

theorem symShift (h : u < v) (l : u < w) (e : v ≤ w) (d a : Nat) :
    Tree.map (shiftVal v d) (s.symbol w a) = s.symbol (w+d) a := by
  rw [s.num_map l.le,s.num_map (by omega)]
  split
  · simp [Tree.map,Tree.mapCols,Tree.mapCol,shiftVal,e,Tree.empty]
  split
  next ha hi =>
    have lt := (s.low (a-1) (by omega)).trans h
    simp [Tree.map,Tree.mapCols,Tree.mapCol,Tree.empty,shiftVal,e,lt.not_ge]
  simp [Tree.map,Tree.mapCols,Scan.treeMapCol_eq_map,Tree.empty,shiftVal,e,repeats]

theorem lineShift (l : c ≤ j) (d : Nat) (R : Row) :
    Tree.mapCol (shiftVal (u+1+c) d) (s.line j R) = s.line (j+d) (push c d R) := by
  rw [Scan.treeMapCol_eq_map]
  simp only [line,push,List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,s.symShift (v:=u+1+c) (w:=u+1+j) (by omega) (by omega) (by omega)]
  simp [shiftVal,QB.shift,Nat.add_assoc]; split <;> rfl

theorem linesShift (l : c ≤ j) (d : Nat) (X : Word) :
    (s.lines j X).map (Tree.mapCol (shiftVal (u+1+c) d)) =
    s.lines (j+d) (X.map (push c d)) := by
  induction X generalizing j with
  | nil => rfl
  | cons a X ih =>
    simp only [lines,List.zipIdx_cons,List.map_cons,s.lineShift l]
    rw [show j+d+1=j+1+d by omega]
    exact congrArg (_ :: ·) (ih (j:=j+1) (by omega))

theorem suffixShift (h : RowsAt 0 D) (hc : c < D.length) (d : Nat) :
    (s.line c (suffix D c Q)).map (fun x => (x.1,Tree.map (shiftVal (u+1+c) d) x.2)) =
      s.line (c+d) (push c d (suffix D c Q)) := by
  rw [← s.lineShift le_rfl,Scan.treeMapCol_eq_map]
  apply List.map_congr_left
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have lt := (tail_info h hc).2 _ hy
  simp [shiftVal,lt.not_ge]

theorem batch_ok (h : RowsAt 0 D) (hc : c < D.length) (ne : Q ≠ []) (n : Nat) :
    batch u (s.word D) c (s.line D.length Q) n = s.lines D.length (blocks D c Q n) := by
  induction n with
  | zero => simp [blocks,batch,chunks,iterDown,lines,Tree.empty,Tree.cols]
  | succ n ih =>
    unfold batch at *
    rw [chunks_next,ih,blocks_next,s.lines_add,block_len hc,s.word_length (by omega),
      s.rest_ok hc ne,s.body,s.lineShift hc.le,s.suffixShift h hc,s.linesShift (by omega)]
    have e : c+1+(n+1)*(D.length-c)=D.length+n*(D.length-c)+1 := by rw [Nat.succ_mul]; omega
    rw [e,show c+(n+1)*(D.length-c)=D.length+n*(D.length-c) by omega]; simp [lines,line]

end R5KLowerPrice.Bridge.Site
