import TenRows

/-! Copy the period-one opening of F, adapting Reach.Cross.shift to its unmarked first row. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Further
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
namespace Ferry
open Next.Twin

def r0 (c : ℕ) : Line := ⟨1,[c,c+2,c+3],[]⟩
def unit (c : ℕ) := [r0 c,r1 c,r2 c,r3 c,r4 c]
def state (V : Diagram) (c : ℕ) := (V ++ unit c) ++ [r5 c]
def repeatRows (c : ℕ) : ℕ → Diagram
  | 0 => []
  | n+1 => unit c ++ repeatRows (c+5) n

variable {c : ℕ} {V : Diagram}

set_option maxHeartbeats 1800000

theorem traces (l : V.length = c+2) :
    trace (state V c) (r3 c) (c+5)=[c+5] ∧ trace (state V c) (r5 c) (c+7)=[c+7] := by
  have i : IBLP.line (state V c) (c+5) = r2 c := by
    rw [IBLP.line,state,List.append_assoc,List.getElem?_append_right (by omega),l,show c+5-1-(c+2)=2 by omega];rfl
  have j : IBLP.line (state V c) (c+7) = r4 c := by
    rw [IBLP.line,state,List.append_assoc,List.getElem?_append_right (by omega),l,show c+7-1-(c+2)=4 by omega];rfl
  have a : (r3 c).paired (c+5) = c+2 := by simp [Line.paired,r3,Line.atN]
  have b : (r5 c).paired (c+7) = c+2 := by simp [Line.paired,r5,Line.atN]
  rw [trace,trace,a,b]
  constructor <;> rw [chase,if_neg (by omega)]
  · rw [i,show (r2 c).pivot=c+2 by rfl,chase,if_pos le_rfl]
  · rw [j,show (r4 c).pivot=c+2 by rfl,chase,if_pos le_rfl]

theorem shift (l : V.length = c+2) : copy (state V c) = state (V ++ unit c) (c+5) := by
  let X := state V c
  have len : X.length = c+8 := by simp [X,state,unit,l,Nat.add_assoc]
  have d : X.drop ((active X).pivot-1) = unit c ++ [r5 c] := by
    rw [show (active X).pivot-1=V.length by rw [show active X=r5 c from lastLine ..,l];rfl]
    rw [show X=V++unit c++[r5 c] by rfl,List.append_assoc,List.drop_left]
  let f := (r5 c).ap X.length
  have a : f c=c+5 := by simp [f,Line.ap,r5,Line.minPt,Line.pivot,Line.count,Line.atN]
  have b : f (c+2)=c+7 := by simp [f,Line.ap,r5,Line.minPt,Line.pivot,Line.count,Line.atN]
  have y (i : ℕ) (h : c+3 ≤ i) : f i=i+5 := by
    unfold f; rw [Line.ap,show (r5 c).minPt=c by rfl,show (r5 c).pivot=c+3 by rfl,
      if_neg (by omega),if_pos h,len];omega
  have keep (r : Line) (m : ℕ) (w : trace X r m = [m]) (h : c+3 ≤ m) : survives X (r5 c) r m = true := by
    rw [survives,w,show (r5 c).pivot=c+3 by rfl];simp [Nat.not_lt.mpr h]
  obtain ⟨u,v⟩ := traces l
  have x₃ := keep _ _ u (by omega)
  have x₅ := keep _ _ v (by omega)
  change copy X = _
  rw [copy,d,show active X=r5 c from lastLine ..,show X.dropLast=V++unit c from List.dropLast_concat]
  rw [state,List.append_assoc (V++unit c)]
  apply congrArg (V++unit c ++ ·)
  simp only [unit,List.map_cons,List.map_nil,List.cons_append,List.nil_append,transfer,
    show (r1 c).marks = [] by rfl,show (r2 c).marks = [] by rfl,show (r3 c).marks = [c+5] by rfl,
    show (r4 c).marks = [] by rfl,show (r5 c).marks = [c+7] by rfl,
    show (r0 c).marks = [] by rfl,List.filter_cons,x₃,x₅,if_true,List.filter_nil,
    show (r5 c).ap X.length = f by rfl]
  simp only [r0,r1,r2,r3,r4,r5,List.map_cons,List.map_nil,a,b,
    y _ le_rfl,y (c+4) (by omega),y (c+5) (by omega),y (c+6) (by omega),
    y (c+7) (by omega),y (c+8) (by omega)]

theorem many (l : V.length = c+2) (n : ℕ) :
    copies (state V c) n = V ++ repeatRows c (n+1) ++ [r5 (c+5*n)] := by
  induction n generalizing V c with
  | zero => simp [copies,state,repeatRows]
  | succ n ih =>
    rw [Link.copies_tail,shift l,ih (by rw [List.length_append,l];rfl),repeatRows.eq_2 c (n+1),
      List.append_assoc V,show c+5+5*n=c+5*(n+1) by omega]

#print axioms traces
#print axioms shift
#print axioms many
end Ferry
end
end OrdinalBridge.TbmsLower.Higher.Multi.Further
