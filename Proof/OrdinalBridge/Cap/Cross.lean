import OrdinalBridge.Cap.Horizon

/-! Trace and preserve the first mark even when its paired point lies below the pivot. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Reach
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
namespace Cross
open Next.Twin

/-- Four fixed low points of the retained period-four line. -/
structure Foot where
  a : ℕ
  b : ℕ
  h : ℕ
  d : ℕ

def Fits (p : Foot) (c : ℕ) := p.a < p.b ∧ p.b < p.h ∧ p.h < p.d ∧ p.d < c

def bar (p : Foot) (c : ℕ) : Line := ⟨4,[p.a,p.b,p.h,p.d,c,c+2,c+3],[c+2]⟩
def unit (p : Foot) (c : ℕ) := [bar p c,r1 c,r2 c,r3 c,r4 c]
def state (V : Diagram) (p : Foot) (c : ℕ) := (V ++ unit p c) ++ [r5 c]
def repeatRows (p : Foot) (c : ℕ) : ℕ → Diagram
  | 0 => []
  | n+1 => unit p c ++ repeatRows p (c+5) n

variable {p : Foot} {c : ℕ} {V : Diagram}

set_option maxHeartbeats 1800000

theorem slot (g : Fits p c) : List.idxOf (c+2) (bar p c).pts = 5 := by
  unfold Fits at g
  simp only [bar,List.idxOf_cons_ne _ (show p.a ≠ c+2 by omega),List.idxOf_cons_ne _ (show p.b ≠ c+2 by omega),
    List.idxOf_cons_ne _ (show p.h ≠ c+2 by omega),List.idxOf_cons_ne _ (show p.d ≠ c+2 by omega),
    List.idxOf_cons_ne _ (show c ≠ c+2 by omega),List.idxOf_cons_self]

theorem bar_kept (g : Fits p c) (X : Diagram) : survives X (r5 c) (bar p c) (c+2) = true := by
  have e : (r5 c).ap X.length p.h = p.h := if_pos (show p.h<c by unfold Fits at g;omega)
  have m : (r5 c).ap X.length (c+2) = c+7 := by simp [Line.ap,r5,Line.minPt,Line.pivot,Line.count,Line.atN]
  have a : (bar p c).paired (c+2) = p.b := by rw [Line.paired,slot g];rfl
  have b : (bar p c).afterPaired (c+2) = p.h := by rw [Line.afterPaired,slot g];rfl
  unfold Fits at g
  rw [survives,trace,a,chase,if_neg (by omega),show (r5 c).pivot=c+3 by rfl,
    List.find?_cons_of_pos (by simp),b,e]
  simp only [m,show (r5 c).minPt=c by rfl]
  simp [r5,show p.h ≤ c by omega]

theorem traces (l : V.length = c+2) :
    trace (state V p c) (r3 c) (c+5)=[c+5] ∧ trace (state V p c) (r5 c) (c+7)=[c+7] := by
  have i : IBLP.line (state V p c) (c+5) = r2 c := by
    rw [IBLP.line,state,List.append_assoc,List.getElem?_append_right (by omega),l,show c+5-1-(c+2)=2 by omega];rfl
  have j : IBLP.line (state V p c) (c+7) = r4 c := by
    rw [IBLP.line,state,List.append_assoc,List.getElem?_append_right (by omega),l,show c+7-1-(c+2)=4 by omega];rfl
  have a : (r3 c).paired (c+5) = c+2 := by simp [Line.paired,r3,Line.atN]
  have b : (r5 c).paired (c+7) = c+2 := by simp [Line.paired,r5,Line.atN]
  rw [trace,trace,a,b]
  constructor <;> rw [chase,if_neg (by omega)]
  · rw [i,show (r2 c).pivot=c+2 by rfl,chase,if_pos le_rfl]
  · rw [j,show (r4 c).pivot=c+2 by rfl,chase,if_pos le_rfl]

theorem shift (g : Fits p c) (l : V.length = c+2) : copy (state V p c) = state (V ++ unit p c) p (c+5) := by
  let X := state V p c
  have len : X.length = c+8 := by simp [X,state,unit,l,Nat.add_assoc]
  have d : X.drop ((active X).pivot-1) = unit p c ++ [r5 c] := by
    rw [show (active X).pivot-1=V.length by rw [show active X=r5 c from lastLine ..,l];rfl]
    rw [show X=V++unit p c++[r5 c] by rfl,List.append_assoc,List.drop_left]
  let f := (r5 c).ap X.length
  have a : f c=c+5 := by simp [f,Line.ap,r5,Line.minPt,Line.pivot,Line.count,Line.atN]
  have b : f (c+2)=c+7 := by simp [f,Line.ap,r5,Line.minPt,Line.pivot,Line.count,Line.atN]
  have y (i : ℕ) (h : c+3 ≤ i) : f i=i+5 := by
    unfold f; rw [Line.ap,show (r5 c).minPt=c by rfl,show (r5 c).pivot=c+3 by rfl,
      if_neg (by omega),if_pos h,len];omega
  have keep (r : Line) (m : ℕ) (w : trace X r m = [m]) (h : c+3 ≤ m) : survives X (r5 c) r m = true := by
    rw [survives,w,show (r5 c).pivot=c+3 by rfl];simp [Nat.not_lt.mpr h]
  obtain ⟨u,v⟩ := traces (p:=p) l
  have x₃ := keep _ _ u (by omega)
  have x₅ := keep _ _ v (by omega)
  have xb := bar_kept g X
  have fx (x : ℕ) (l : x < c) : f x=x := if_pos l
  unfold Fits at g
  change copy X = _
  rw [copy,d,show active X=r5 c from lastLine ..,show X.dropLast=V++unit p c from List.dropLast_concat]
  rw [state,List.append_assoc (V++unit p c)]
  apply congrArg (V++unit p c ++ ·)
  simp only [unit,List.map_cons,List.map_nil,List.cons_append,List.nil_append,transfer,
    show (r1 c).marks = [] by rfl,show (r2 c).marks = [] by rfl,show (r3 c).marks = [c+5] by rfl,
    show (r4 c).marks = [] by rfl,show (r5 c).marks = [c+7] by rfl,
    show (bar p c).marks = [c+2] by rfl,List.filter_cons,x₃,x₅,xb,if_true,List.filter_nil,
    show (r5 c).ap X.length = f by rfl]
  simp only [bar,r1,r2,r3,r4,r5,List.map_cons,List.map_nil,a,b,
    fx p.a (by omega),fx p.b (by omega),fx p.h (by omega),fx p.d (by omega),
    y _ le_rfl,y (c+4) (by omega),y (c+5) (by omega),y (c+6) (by omega),
    y (c+7) (by omega),y (c+8) (by omega)]

theorem many (g : Fits p c) (l : V.length = c+2) (n : ℕ) :
    copies (state V p c) n = V ++ repeatRows p c (n+1) ++ [r5 (c+5*n)] := by
  induction n generalizing V c with
  | zero => simp [copies,state,repeatRows]
  | succ n ih =>
    rw [Link.copies_tail,shift g l,ih (by unfold Fits at *;omega) (by rw [List.length_append,l];rfl),repeatRows.eq_2 p c (n+1),
      List.append_assoc V,show c+5+5*n=c+5*(n+1) by omega]

#print axioms bar_kept
#print axioms shift
#print axioms many
end Cross
end
end OrdinalBridge.TbmsLower.Higher.Multi.Reach
