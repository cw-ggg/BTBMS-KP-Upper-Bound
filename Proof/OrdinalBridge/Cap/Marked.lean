import OrdinalBridge.Cap.Verify
import OrdinalBridge.Fork.Fork

/-! The original starred predecessor. The translated six-point control and
its scan are adapted from the independent `starred/Starred.lean` calculation. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Marked
open IBLP IBLP.WF030 IBLP.Shift Forest
def low (c : ℕ) : Line := ⟨1,[c,c+1,c+2],[]⟩
def arc (c : ℕ) : Line := ⟨2,[c,c+1,c+2,c+3],[]⟩
def high (c : ℕ) : Line := ⟨3,[c,c+1,c+2,c+3,c+4],[]⟩
def tag (c : ℕ) : Line := ⟨3,[c,c+1,c+2,c+3,c+4,c+5],[c+4]⟩
def tri (c : ℕ) := [low c,arc c,high c]
def start (V : Diagram) (c : ℕ) := (V ++ tri c) ++ [tag c]
def ladder (c : ℕ) : ℕ → Diagram
  | 0 => []
  | n+1 => tri c ++ ladder (c+3) n

variable {V : Diagram} {c : ℕ}

theorem trace_tag (e : V.length=c+1) : trace (start V c) (tag c) (c+4) = [c+4] := by
  have p : (tag c).paired (c+4) = c+1 := by
    simp [Line.paired,tag,Line.atN]
  have h : IBLP.line (start V c) (c+4) = high c := by
    rw [IBLP.line,start,List.append_assoc,List.getElem?_append_right (by omega),e,
        show c+4-1-(c+1)=2 by omega];rfl
  rw [trace,p,chase,if_neg (by omega),h,show (high c).pivot=c+1 by rfl,chase,if_pos le_rfl]

theorem keeps (e : V.length=c+1) : survives (start V c) (tag c) (tag c) (c+4) = true := by
  rw [survives,trace_tag e,show (tag c).pivot=c+2 by rfl]
  simp

theorem slide (e : V.length=c+1) : copy (start V c) = start (V++tri c) (c+3) := by
  let X := start V c
  have len : X.length=c+5 := by simp [X,start,tri,e,Nat.add_assoc]
  have d : X.drop ((active X).pivot-1)=tri c ++ [tag c] := by
    rw [show (active X).pivot-1=V.length by rw [show active X=tag c from lastLine ..,e];rfl]
    rw [show X=V++tri c++[tag c] by rfl,List.append_assoc,List.drop_left]
  let f := (tag c).ap X.length
  have a : f c=c+3 := by simp [f,Line.ap,tag,Line.minPt,Line.pivot,Line.count,Line.atN]
  have b : f (c+1)=c+4 := by simp [f,Line.ap,tag,Line.minPt,Line.pivot,Line.count,Line.atN]
  have y (i : ℕ) (h : c+2 ≤ i) : f i=i+3 := by
    unfold f; rw [Line.ap,show (tag c).minPt=c by rfl,show (tag c).pivot=c+2 by rfl,
      if_neg (by omega),if_pos h,len];omega
  change copy X = _
  rw [copy,d,show active X=tag c from lastLine ..,show X.dropLast=V++tri c from List.dropLast_concat]
  have g : (tag c).marks.filter (survives X (tag c) (tag c)) = [c+4] := by
    change [c+4].filter _ = _
    rw [List.filter_cons,show survives X (tag c) (tag c) (c+4)=true from keeps e];rfl
  have shift : (tag c).ap X.length = f := rfl
  rw [start,List.append_assoc (V++tri c)]
  apply congrArg (V++tri c ++ ·)
  simp only [tri,List.map_cons,List.map_nil,List.cons_append,List.nil_append,transfer,g,shift,
    show (low c).pts=[c,c+1,c+2] by rfl,show (arc c).pts=[c,c+1,c+2,c+3] by rfl,
    show (high c).pts=[c,c+1,c+2,c+3,c+4] by rfl,show (tag c).pts=[c,c+1,c+2,c+3,c+4,c+5] by rfl,
    a,b,y _ (le_refl _),y (c+3) (by omega),y (c+4) (by omega),y (c+5) (by omega)]
  rfl

theorem raw (e : V.length=c+1) (n : ℕ) :
    (copies (start V c) n).dropLast = V ++ ladder c (n+1) := by
  induction n generalizing V c with
  | zero => simp [copies,start,ladder]
  | succ n ih =>
    rw [Link.copies_tail,slide e,ih (by rw [List.length_append,e];rfl),List.append_assoc,ladder.eq_2 c (n+1)]

private theorem dry_ladder (e : V.length=c+1) (n : ℕ) (bk : Book) :
    scan (ladder c n).length V bk (ladder c n) = V ++ ladder c n := by
  induction n generalizing V c bk with
  | zero => simp [ladder,scan]
  | succ n ih =>
    have l : IBLP.gap V (low c) = [] := by rfl
    have t : IBLP.gap (V ++ [low c]) (arc c) = [] := by
      apply noGap
      change (IBLP.line _ (c+2)).father ≤ c+1
      rw [IBLP.line,List.getElem?_append_right (by omega),e,show c+2-1-(c+1)=0 by omega];exact le_rfl
    have h : IBLP.gap ((V ++ [low c]) ++ [arc c]) (high c) = [] := by
      apply noGap
      change (IBLP.line _ (c+2)).father ≤ c+1
      rw [List.append_assoc,IBLP.line,List.getElem?_append_right (by omega),e,show c+2-1-(c+1)=0 by omega];exact le_rfl
    rw [ladder,←List.append_assoc]
    change scan ((ladder (c+3) n).length+3) V bk (low c :: arc c :: high c :: ladder (c+3) n) = _
    rw [step_scan,show markCompletion V bk (low c)=low c by rfl,l]
    change scan ((ladder (c+3) n).length+2) (V++[low c]) (bk++[[]]) (arc c :: high c :: ladder (c+3) n) = _
    rw [step_scan,show markCompletion _ _ (arc c)=arc c from rfl,t]
    change scan ((ladder (c+3) n).length+1) ((V++[low c])++[arc c]) ((bk++[[]])++[[]]) (high c :: ladder (c+3) n) = _
    rw [step_scan,show markCompletion _ _ (high c)=high c from rfl,h]
    change scan (ladder (c+3) n).length (((V++[low c])++[arc c])++[high c]) (((bk++[[]])++[[]])++[[]]) (ladder (c+3) n) = _
    rw [List.append_assoc,List.append_assoc]
    exact ih (by rw [List.length_append,e];rfl) _

theorem ladder_next (c n : ℕ) : ladder c (n+1) = ladder c n ++ tri (c+3*n) := by
  induction n generalizing c with
  | zero => simp [ladder]
  | succ n ih =>
    rw [ladder.eq_2 c (n+1),ih,ladder.eq_2 c n,List.append_assoc,show c+3+3*n=c+3*(n+1) by omega]

def Q := fromLimit 0 [2,1,1,1,1,1,1,1,2,2]
def top := fromLimit 0 [2,1,1,1,1,1,1,1,2]
def control : Line := ⟨3,[0,1,5,6,7,8],[7]⟩
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem address : Q = chain 1 ++ [control] := by
  change run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,2]) = _
  rw [from02];cbv

theorem path : Path D Q := by
  change Path D (run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2,2]))
  rw [from02];exact below_run Path.belowB _

theorem first_trace : trace Q control 7 = [7] ∧ survives Q control control 7 = true := by
  rw [address];decide

theorem first_copy : copy Q = start (chain 1) 6 := by rw [address];cbv

theorem raw_Q (n : ℕ) : (copies Q (n+1)).dropLast = chain 1 ++ ladder 6 (n+1) := by
  rw [Link.copies_tail,first_copy];exact raw (by rfl) n

theorem branches (n : ℕ) : op Q (n+2) = chain 1 ++ ladder 6 (n+1) := by
  rw [expand_op (by rw [address];decide),expand,raw_Q,
    show Q.length-1 = (chain 1).length by rw [address];rfl,List.drop_left,
    show Q.dropLast = chain 1 by rw [address,List.dropLast_concat]]
  exact dry_ladder (by rfl) _ _

theorem rank_Q : R Q = ⨆ n : ℕ, R (chain 1 ++ ladder 6 (n+1)) := by
  rw [expand_lim (sound030.ofPath path) (by rw [address];decide)]
  simp_rw [branches]

theorem strict (n : ℕ) : R (op Q (n+2)) < R (op Q (n+3)) := by
  have p := (sound030.ofPath path).next (n+3)
  rw [branches (n+1),ladder_next 6 (n+1),←List.append_assoc] at p ⊢
  rw [branches n]
  apply proper_lt p (List.prefix_append _ _)
  intro e
  have h := congrArg List.length e
  rw [List.length_append,List.length_append,List.length_append,show (tri (6+3*(n+1))).length=3 by rfl] at h
  omega

theorem lower : R parent < R (op Q 2) := by
  have p := (sound030.ofPath path).next 2
  rw [branches 0] at p ⊢
  rw [parent_address]
  exact proper_lt p (show state 0 <+: chain 1 ++ ladder 6 1 from
    ⟨[arc 6,high 6],rfl⟩) (by decide)

theorem next_window : op top 3 = Q ++
    [⟨3,[0,1,5,7,9],[]⟩,⟨4,[0,1,5,6,7,9,10],[9]⟩,⟨4,[0,1,5,6,7,9,10,11],[9,10]⟩] := by
  rw [address]
  change op (run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2])) 3 = _
  rw [from02];cbv

/-- The marked terminal line is retained until the final truncation. -/
theorem complete_state (e : V.length = c+1) (n : ℕ) :
    copies (start V c) n = V ++ ladder c (n+1) ++ [tag (c+3*n)] := by
  induction n generalizing V c with
  | zero => simp [copies,ladder,start]
  | succ n ih =>
    rw [Link.copies_tail,slide e,ih (by rw [List.length_append,e];rfl),ladder.eq_2 c (n+1),
      List.append_assoc V,show c+3+3*n=c+3*(n+1) by omega]

theorem copies_Q (n : ℕ) : copies Q (n+1) = chain 1 ++ ladder 6 (n+1) ++ [tag (6+3*n)] := by
  rw [Link.copies_tail,first_copy];exact complete_state rfl _

theorem small : op Q 0 = chain 1 ∧ op Q 1 = parent := by
  rw [address,parent_address];constructor <;> cbv

theorem top_path : Path D top := by
  change Path D (run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2]))
  rw [from02];exact below_run Path.belowB _

theorem next_strict : R Q < R (op top 3) ∧ R (op top 3) < R top := by
  have h := sound030.ofPath top_path
  have p := h.next 3
  refine ⟨?_,step_lt h ⟨?_,3,rfl⟩⟩
  · rw [next_window] at p ⊢
    exact proper_lt p (List.prefix_append _ _) (by simp)
  change run op (fromLimit 0 [2]) (List.replicate 7 1 ++ [2]) ≠ []
  rw [from02];cbv;simp

#print axioms first_trace
#print axioms first_copy
#print axioms keeps
#print axioms slide
#print axioms raw_Q
#print axioms copies_Q
#print axioms branches
#print axioms rank_Q
#print axioms strict
#print axioms lower
#print axioms small
#print axioms next_window
#print axioms next_strict
end OrdinalBridge.TbmsLower.Higher.Multi.Marked
