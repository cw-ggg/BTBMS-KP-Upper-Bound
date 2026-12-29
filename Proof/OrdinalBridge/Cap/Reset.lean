import OrdinalBridge.Cap.Window

/-! Expansion after an arbitrary nonempty prefix. The empty-gap argument follows Marked. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Next
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section

def cap (u : ℕ) : Diagram := [⟨1,[0,1,u+1],[]⟩,⟨2,[0,1,u+1,u+2],[]⟩,⟨3,[0,1,u+1,u+2,u+3],[]⟩]
def closing (u : ℕ) : Line := ⟨3,[0,1,u+1,u+2,u+3,u+4],[u+3]⟩
def resetRows (u : ℕ) := cap u ++ [closing u]
def locked (V : Diagram) := V ++ resetRows V.length

theorem lock_eq (V : Diagram) : locked V = (V ++ cap V.length) ++ [closing V.length] :=
  (List.append_assoc ..).symm

theorem trace_seal {V : Diagram} (l : 0 < V.length) :
    trace (locked V) (closing V.length) (V.length+3) = [V.length+3] := by
  have pp : (closing V.length).paired (V.length+3) = 1 := by
    simp [Line.paired,Line.atN,closing]
  have h : (IBLP.line (locked V) (V.length+3)).pivot = 1 := by
    rw [IBLP.line,locked,List.getElem?_append_right (by omega),show V.length+3-1-V.length=2 by omega];rfl
  rw [trace,pp,chase,if_neg (by omega),h,chase,if_pos le_rfl]

theorem copy_lock {V : Diagram} (l : 0 < V.length) :
    copy (locked V) = Marked.start (V ++ cap V.length) (V.length+2) := by
  let u := V.length
  let f := (closing u).ap (u+4)
  have len : (locked V).length = u+4 := by rw [locked,List.length_append];rfl
  have a : f 0 = u+2 := by simp [f,Line.ap,closing,Line.minPt,Line.pivot,Line.count,Line.atN]
  have b : f 1 = u+3 := by
    have : 0 < u := l
    simp [f,Line.ap,closing,Line.minPt,Line.pivot,Line.count,Line.atN];omega
  have c (i : ℕ) (p : u+1 ≤ i) : f i = i+3 := by
    unfold f;rw [Line.ap,show (closing u).minPt=0 by rfl,show (closing u).pivot=u+1 by rfl,
      if_neg (by omega),if_pos p];omega
  have g : (closing u).marks.filter (survives (locked V) (closing u) (closing u)) = [u+3] := by
    have t : survives (locked V) (closing u) (closing u) (u+3) = true := by
      rw [survives,trace_seal l,show (closing u).pivot=u+1 by rfl];simp [u]
    change [u+3].filter _ = _
    rw [List.filter_cons,t];rfl
  have e : active (locked V) = closing u := by rw [lock_eq,lastLine]
  have d : (locked V).drop ((closing u).pivot-1) = resetRows u := List.drop_left' (show V.length=u+1-1 by rfl)
  have prev : (locked V).dropLast = V ++ cap u := by rw [lock_eq,List.dropLast_concat]
  change copy (locked V) = Marked.start (V ++ cap u) (u+2)
  rw [copy,e,d,prev,Marked.start,List.append_assoc (V ++ cap u)]
  apply congrArg (V ++ cap u ++ ·)
  have last : transfer (locked V) (closing u) (closing u) = tag (u+2) := by
    rw [transfer,len,g]
    change Line.mk 3 ([0,1,u+1,u+2,u+3,u+4].map f) ([u+3].map f) = _
    simp only [List.map_cons,List.map_nil,a,b,c _ (le_refl _),c (u+2) (by omega),
      c (u+3) (by omega),c (u+4) (by omega)]
    rfl
  simp only [resetRows,cap,List.cons_append,List.nil_append,List.map_cons,List.map_nil,last]
  simp only [transfer,len,show (closing u).ap (u+4)=f by rfl,List.map_cons,List.map_nil,List.filter_nil,
    a,b,c _ (le_refl _),c (u+2) (by omega),c (u+3) (by omega)]
  rfl
theorem dry_ladder {V : Diagram} {c : ℕ} (e : V.length=c+1) (n : ℕ) (bk : Book) :
    scan (ladder c n).length V bk (ladder c n) = V ++ ladder c n := by
  induction n generalizing V c bk with
  | zero => simp [ladder,scan]
  | succ n ih =>
    have l : IBLP.gap V (low c) = [] := by rfl
    have t : IBLP.gap (V ++ [low c]) (arc c) = [] := by
      apply noGap
      change (IBLP.line _ (c+2)).father ≤ c+1
      rw [IBLP.line,List.getElem?_append_right (by omega),e,show c+2-1-(c+1)=0 by omega];exact le_rfl
    have h : IBLP.gap ((V ++ [low c]) ++ [arc c]) (Marked.high c) = [] := by
      apply noGap
      change (IBLP.line _ (c+2)).father ≤ c+1
      rw [List.append_assoc,IBLP.line,List.getElem?_append_right (by omega),e,show c+2-1-(c+1)=0 by omega];exact le_rfl
    rw [ladder,←List.append_assoc]
    change scan ((ladder (c+3) n).length+3) V bk (low c :: arc c :: Marked.high c :: ladder (c+3) n) = _
    rw [step_scan,show markCompletion V bk (low c)=low c by rfl,l]
    change scan ((ladder (c+3) n).length+2) (V++[low c]) (bk++[[]]) (arc c :: Marked.high c :: ladder (c+3) n) = _
    rw [step_scan,show markCompletion _ _ (arc c)=arc c from rfl,t]
    change scan ((ladder (c+3) n).length+1) ((V++[low c])++[arc c]) ((bk++[[]])++[[]]) (Marked.high c :: ladder (c+3) n) = _
    rw [step_scan,show markCompletion _ _ (Marked.high c)=Marked.high c from rfl,h]
    change scan (ladder (c+3) n).length (((V++[low c])++[arc c])++[Marked.high c]) (((bk++[[]])++[[]])++[[]]) (ladder (c+3) n) = _
    rw [List.append_assoc,List.append_assoc]
    exact ih (by rw [List.length_append,e];rfl) _


theorem lock_step {V : Diagram} (l : 0 < V.length) (n : ℕ) :
    op (locked V) (n+2) = V ++ cap V.length ++ ladder (V.length+2) (n+1) := by
  have len : (V ++ cap V.length).length=V.length+2+1 := by rw [List.length_append];rfl
  rw [expand_op (by rw [lock_eq,lastLine];exact Nat.zero_lt_succ _),expand,Link.copies_tail,copy_lock l,
    Marked.raw len,show (locked V).length-1 = (V ++ cap V.length).length by simp [lock_eq],List.drop_left,
    show (locked V).dropLast=V ++ cap V.length by rw [lock_eq,List.dropLast_concat]]
  exact dry_ladder len _ _

#print axioms copy_lock
#print axioms lock_step
end
end OrdinalBridge.TbmsLower.Higher.Multi.Next
