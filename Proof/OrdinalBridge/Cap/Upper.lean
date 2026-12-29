import OrdinalBridge.Cap.TwinScan

/-! The raw copies at the parent and the strict prefix property after scanning. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Next
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
namespace Upper

def pair (c : ℕ) : Line := ⟨2,[0,1,c,c+1],[]⟩
def state (V : Diagram) (c : ℕ) := (V ++ [pair c]) ++ [low c]
def start := four ++ [⟨1,[0,1,5],[]⟩]
def raw : ℕ → Diagram
  | 0 => []
  | n+1 => raw n ++ [pair (6+n)]

variable {V : Diagram} {c : ℕ}

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

theorem address : top = state start 5 := by
  change run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2]) = _
  rw [from02];cbv

theorem copy_state (l : V.length = c) (p : 1 < c) :
    copy (state V c) = state (V ++ [pair c]) (c+1) := by
  let f := (low c).ap (state V c).length
  have a : f 0=0 := if_pos (by change 0<c;omega)
  have b : f 1=1 := if_pos p
  have d : f c=c+1 := by simp [f,Line.ap,low,Line.minPt,Line.pivot,Line.count,Line.atN]
  have y (i : ℕ) (h : c+1 ≤ i) : f i=i+1 := by
    unfold f;rw [Line.ap,show (low c).minPt=c by rfl,show (low c).pivot=c+1 by rfl,
      if_neg (by omega),if_pos h];simp [state,l]
  have r : (state V c).drop ((active (state V c)).pivot-1) = [pair c,low c] := by
    rw [show (active (state V c)).pivot-1=V.length by rw [state,lastLine,l];rfl,state,List.append_assoc,List.drop_left];rfl
  rw [copy,r,show active (state V c)=low c from lastLine ..,
    show (state V c).dropLast=V++[pair c] from List.dropLast_concat]
  simp only [List.map_cons,List.map_nil,transfer,show (low c).ap (state V c).length=f by rfl]
  simp only [pair,low,List.map_cons,List.map_nil,List.filter_nil,a,b,d,y _ le_rfl,y (c+2) (by omega)]
  simp [state,pair,low]

theorem raw_len (n : ℕ) : (raw n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [raw,ih]

theorem top_copies (n : ℕ) : copies top (n+1) = state (start ++ [pair 5] ++ raw n) (6+n) := by
  induction n with
  | zero => rw [address];exact copy_state (by rfl) (by decide)
  | succ n ih =>
    rw [copies,ih,copy_state (by simp [raw_len,show start.length=5 from rfl];omega) (by omega),raw,
      ←List.append_assoc,show 6+n.succ=6+n+1 by omega]

theorem top_op (n : ℕ) : op top (n+2) =
    scan (raw (n+1)).length (start ++ [pair 5]) (List.replicate 6 []) (raw (n+1)) := by
  rw [expand_op (by rw [address,state,lastLine];exact Nat.zero_lt_succ _),expand,top_copies,state,List.dropLast_concat,
    List.append_assoc (start++[pair 5]),←raw.eq_2 n,show top.length-1 = (start++[pair 5]).length by rw [address];rfl,
    List.drop_left,show top.dropLast = start++[pair 5] by rw [address,state,List.dropLast_concat]]
  rfl

theorem scan_more (V A : Diagram) (b : Book) (r : Line) :
    ∃ B : Diagram, B ≠ [] ∧ scan (A++[r]).length V b (A++[r]) = scan A.length V b A ++ B := by
  induction k : A.length generalizing V b r A with
  | zero =>
    have e := List.length_eq_zero_iff.mp k;subst A
    rw [List.nil_append,List.length_singleton,step_scan]
    refine ⟨_,?_,rfl⟩
    unfold family;split <;> simp
  | succ n ih =>
    cases A with
    | nil => simp at k
    | cons t A =>
      rw [List.cons_append,List.length_cons,step_scan,step_scan]
      unfold remainder;split
      · exact ih _ _ _ _ (Nat.succ.inj k)
      simp only [List.map_append,List.map_cons,List.map_nil]
      have d := Nat.succ.inj k
      generalize f : raiseAfter _ _ = F
      have m := ih (V ++ family (V.length+1) (markCompletion V b t) (IBLP.gap V (markCompletion V b t))) (A.map F) (b ++ IBLP.gap V (markCompletion V b t) :: List.replicate (IBLP.gap V (markCompletion V b t)).length []) (F r) (by rw [List.length_map,d])
      simpa only [List.length_append,List.length_map,List.length_singleton,d] using m

theorem strict (n : ℕ) : R (op top (n+2)) < R (op top (n+3)) := by
  have p := (sound030.ofPath top_path).next (n+3)
  obtain ⟨B,h,e⟩ := scan_more (start ++ [pair 5]) (raw (n+1)) (List.replicate 6 []) (pair (6+(n+1)))
  rw [top_op (n+1),raw.eq_2 (n+1),e] at p ⊢
  rw [top_op n]
  exact proper_lt p (List.prefix_append _ _) (by simp [h])

theorem rank_top : R top = ⨆ n : ℕ, R (scan (raw (n+1)).length (start ++ [pair 5]) (List.replicate 6 []) (raw (n+1))) := by
  rw [expand_lim (sound030.ofPath top_path) (by rw [address,state,lastLine];exact Nat.zero_lt_succ _)]
  simp_rw [top_op]

theorem child (n : ℕ) : R (op top n) < R top :=
  step_lt (sound030.ofPath top_path) ⟨by rw [address,state];simp,n,rfl⟩

#print axioms top_copies
#print axioms top_op
#print axioms scan_more
#print axioms strict
#print axioms rank_top
end Upper
end
end OrdinalBridge.TbmsLower.Higher.Multi.Next
