import OrdinalBridge.Cap.CapResult

/-! Full double-star copying states for the third child. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Next
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
namespace Twin

def r1 (c : ℕ) : Line := ⟨2,[c,c+2,c+3,c+4],[]⟩
def r2 (c : ℕ) : Line := ⟨3,[c,c+2,c+3,c+4,c+5],[]⟩
def r3 (c : ℕ) : Line := ⟨3,[c,c+2,c+3,c+4,c+5,c+6],[c+5]⟩
def r4 (c : ℕ) : Line := ⟨3,[c,c+2,c+3,c+5,c+7],[]⟩
def r5 (c : ℕ) : Line := ⟨4,[c,c+2,c+3,c+4,c+5,c+7,c+8],[c+7]⟩
def last (c : ℕ) : Line := ⟨4,[c,c+2,c+3,c+4,c+5,c+7,c+8,c+9],[c+7,c+8]⟩
def five (c : ℕ) := [r1 c,r2 c,r3 c,r4 c,r5 c]
def six (V : Diagram) (c : ℕ) := (V ++ five c) ++ [last c]
def blocks (c : ℕ) : ℕ → Diagram
  | 0 => []
  | i+1 => five c ++ blocks (c+5) i

def first := Q ++ [⟨3,[0,1,5,7,9],[]⟩,⟨4,[0,1,5,6,7,9,10],[9]⟩]
variable {V : Diagram} {c : ℕ}

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

theorem first_copy : copy (op top 3) = six first 7 := by
  rw [next_window,first,Marked.address];cbv

theorem traces (l : V.length = c+3) :
    trace (six V c) (r3 c) (c+5) = [c+5] ∧ trace (six V c) (r5 c) (c+7) = [c+7] ∧
    trace (six V c) (last c) (c+7) = [c+7] ∧ trace (six V c) (last c) (c+8) = [c+8] := by
  have i : IBLP.line (six V c) (c+5) = r2 c := by
    rw [IBLP.line,six,List.append_assoc,List.getElem?_append_right (by omega),l,show c+5-1-(c+3)=1 by omega];rfl
  have j : IBLP.line (six V c) (c+7) = r4 c := by
    rw [IBLP.line,six,List.append_assoc,List.getElem?_append_right (by omega),l,show c+7-1-(c+3)=3 by omega];rfl
  have k : IBLP.line (six V c) (c+8) = r5 c := by
    rw [IBLP.line,six,List.append_assoc,List.getElem?_append_right (by omega),l,show c+8-1-(c+3)=4 by omega];rfl
  have a : (r3 c).paired (c+5) = c+2 := by simp [Line.paired,r3,Line.atN]
  have b : (r5 c).paired (c+7) = c+2 := by simp [Line.paired,r5,Line.atN]
  have d : (last c).paired (c+7) = c+2 := by simp [Line.paired,last,Line.atN]
  have e : (last c).paired (c+8) = c+3 := by simp [Line.paired,last,Line.atN]
  rw [trace,trace,trace,trace,a,b,d,e]
  refine ⟨?_,?_,?_,?_⟩ <;> rw [chase,if_neg (by omega)]
  · rw [i,show (r2 c).pivot=c+2 by rfl,chase,if_pos le_rfl]
  · rw [j,show (r4 c).pivot=c+2 by rfl,chase,if_pos le_rfl]
  · rw [j,show (r4 c).pivot=c+2 by rfl,chase,if_pos le_rfl]
  · rw [k,show (r5 c).pivot=c+3 by rfl,chase,if_pos le_rfl]

theorem copy_six (l : V.length = c+3) : copy (six V c) = six (V ++ five c) (c+5) := by
  let X := six V c
  have len : X.length=c+9 := by simp [X,six,five,l,Nat.add_assoc]
  have d : X.drop ((active X).pivot-1)=five c ++ [last c] := by
    rw [show (active X).pivot-1=V.length by rw [show active X=last c from lastLine ..,l];rfl]
    rw [show X=V++five c++[last c] by rfl,List.append_assoc,List.drop_left]
  let f := (last c).ap X.length
  have a : f c=c+5 := by simp [f,Line.ap,last,Line.minPt,Line.pivot,Line.count,Line.atN]
  have b : f (c+2)=c+7 := by simp [f,Line.ap,last,Line.minPt,Line.pivot,Line.count,Line.atN]
  have w : f (c+3)=c+8 := by simp [f,Line.ap,last,Line.minPt,Line.pivot,Line.count,Line.atN]
  have y (i : ℕ) (h : c+4 ≤ i) : f i=i+5 := by
    unfold f; rw [Line.ap,show (last c).minPt=c by rfl,show (last c).pivot=c+4 by rfl,
      if_neg (by omega),if_pos h,len];omega
  have keep (r : Line) (m : ℕ) (p : trace X r m = [m]) (h : c+4 ≤ m) : survives X (last c) r m = true := by
    rw [survives,p,show (last c).pivot=c+4 by rfl];simp [Nat.not_lt.mpr h]
  obtain ⟨u,v,e,g⟩ := traces l
  have x₃ := keep _ _ u (by omega)
  have x₅ := keep _ _ v (by omega)
  have x₇ := keep _ _ e (by omega)
  have x₈ := keep _ _ g (by omega)
  change copy X = _
  rw [copy,d,show active X=last c from lastLine ..,show X.dropLast=V++five c from List.dropLast_concat]
  rw [six,List.append_assoc (V++five c)]
  apply congrArg (V++five c ++ ·)
  simp only [five,List.map_cons,List.map_nil,List.cons_append,List.nil_append,transfer,
    show (r1 c).marks = [] by rfl,show (r2 c).marks = [] by rfl,show (r3 c).marks = [c+5] by rfl,
    show (r4 c).marks = [] by rfl,show (r5 c).marks = [c+7] by rfl,
    show (last c).marks = [c+7,c+8] by rfl,List.filter_cons,x₃,x₅,x₇,x₈,if_true,List.filter_nil]
  simp only [show (last c).ap X.length = f by rfl]
  simp only [r1,r2,r3,r4,r5,last,List.map_cons,List.map_nil,
    a,b,w,y _ le_rfl,y (c+5) (by omega),y (c+6) (by omega),y (c+7) (by omega),
    y (c+8) (by omega),y (c+9) (by omega)]

theorem many (l : V.length = c+3) (n : ℕ) :
    copies (six V c) n = V ++ blocks c (n+1) ++ [last (c+5*n)] := by
  induction n generalizing V c with
  | zero => simp [copies,six,blocks]
  | succ n ih =>
    rw [Link.copies_tail,copy_six l,ih (by rw [List.length_append,l];rfl),blocks.eq_2 c (n+1),
      List.append_assoc V,show c+5+5*n=c+5*(n+1) by omega]

theorem copies_three (n : ℕ) : copies (op top 3) (n+1) = first ++ blocks 7 (n+1) ++ [last (7+5*n)] := by
  rw [Link.copies_tail,first_copy];exact many (by rw [first,Marked.address];rfl) _

#print axioms traces
#print axioms first_copy
#print axioms copy_six
#print axioms copies_three
end Twin
end
end OrdinalBridge.TbmsLower.Higher.Multi.Next
