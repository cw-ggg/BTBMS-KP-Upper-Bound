import OrdinalBridge.Cap.Cross

/-! Compute the actual children of every nontrivial five-row branch. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Reach
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
namespace Cross
open Next.Twin
variable {p : Foot} {c : ℕ} {V : Diagram}

theorem clean (g : Fits p c) (l : V.length = c+2) (h : (IBLP.line V p.d).father ≤ p.h) (n b : ℕ) :
    scan (repeatRows p c n).length V (List.replicate b []) (repeatRows p c n) = V ++ repeatRows p c n := by
  induction n generalizing V c b with
  | zero => simp [repeatRows,scan]
  | succ n ih =>
    rw [repeatRows,←List.append_assoc]
    let W := V ++ unit p c
    unfold Fits at g
    have gh : (IBLP.line W p.d).father ≤ p.h := by
      rw [IBLP.line,show W=V++unit p c by rfl,List.getElem?_append_left (by omega)];exact h
    have e (T : Diagram) : (IBLP.line (V++(bar p c :: T)) (c+3)).father ≤ c+2 := by
      rw [IBLP.line,List.getElem?_append_right (by omega),l,show c+3-1-(c+2)=0 by omega];exact le_rfl
    have f (T : Diagram) : (IBLP.line (V++(bar p c :: r1 c :: T)) (c+4)).father ≤ c+3 := by
      rw [IBLP.line,List.getElem?_append_right (by omega),l,show c+4-1-(c+2)=1 by omega];exact le_rfl
    have a (U : Diagram) (i : ℕ) : markCompletion U (List.replicate i []) (r3 c) = r3 c := by
      apply empty_mark _ _ (m:=c+5) rfl
      simp [r3,List.pairwise_cons]
    have d : markCompletion V (List.replicate b []) (bar p c) = bar p c := by
      apply empty_mark _ _ (m:=c+2) rfl
      simp [bar,List.pairwise_cons];omega
    simp only [unit,List.cons_append,List.nil_append]
    rw [one V b _ _ d h,one _ _ (r1 c) _ rfl (e []),List.append_assoc]
    simp only [List.singleton_append]
    rw [one _ _ (r2 c) _ rfl (e _),List.append_assoc]
    simp only [List.cons_append,List.nil_append]
    rw [one _ _ _ _ (a _ _) (f _),List.append_assoc]
    simp only [List.cons_append,List.nil_append]
    rw [one _ _ (r4 c) _ rfl (e _),List.append_assoc]
    exact ih (by unfold Fits;omega) (by rw [List.length_append,l];rfl) gh _

theorem state_op (g : Fits p c) (l : V.length=c+2) (h : (IBLP.line V p.d).father ≤ p.h) (n : ℕ) :
    op (state V p c) (n+2) = V ++ repeatRows p c (n+2) := by
  rw [expand_op (by rw [state,lastLine];exact Nat.zero_lt_succ _),expand,many g l,List.dropLast_concat,
    repeatRows.eq_2 p c (n+1),←List.append_assoc,show (state V p c).length-1=(V ++ unit p c).length by simp [state],
    List.drop_left,show (state V p c).dropLast=V++unit p c by rw [state,List.dropLast_concat]]
  apply clean (by unfold Fits at *;omega) (by rw [List.length_append,l];rfl)
  rw [IBLP.line,List.getElem?_append_left (by unfold Fits at g;omega)];exact h

theorem repeat_next (p : Foot) (c n : ℕ) : repeatRows p c (n+1) = repeatRows p c n ++ unit p (c+5*n) := by
  induction n generalizing c with
  | zero => simp [repeatRows]
  | succ n ih =>
    rw [repeatRows.eq_2 p c (n+1),ih,repeatRows.eq_2 p c n,List.append_assoc,show c+5+5*n=c+5*(n+1) by omega]

def start := Q ++ [⟨3,[0,1,5,7,9],[]⟩]
def initial : Foot := ⟨0,1,5,6⟩
def leg (c : ℕ) : Foot := ⟨c,c+2,c+3,c+4⟩
def before (i : ℕ) := Next.Twin.first ++ Next.Twin.blocks 7 i
def left (i : ℕ) := 7+5*i
def preRows : ℕ → Diagram
  | 0 => start
  | i+1 => before i ++ [r1 (left i),r2 (left i),r3 (left i),r4 (left i)]
def foot : ℕ → Foot
  | 0 => initial
  | i+1 => leg (left i)

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

theorem before_len (i : ℕ) : (before i).length = left i + 3 := by
  induction i with
  | zero => rw [before,Next.Twin.first,Marked.address];rfl
  | succ i ih =>
    rw [before,blocks_next,←List.append_assoc,List.length_append,show (five (7+5*i)).length=5 by rfl]
    unfold before left at ih;unfold left;omega

theorem ok (i : ℕ) : Fits (foot i) (left i) ∧ (preRows i).length = left i + 2 ∧
    (IBLP.line (preRows i) (foot i).d).father ≤ (foot i).h := by
  cases i with
  | zero => rw [preRows,start,Marked.address];exact ⟨by unfold Fits; decide,rfl,le_rfl⟩
  | succ i =>
    rw [preRows,foot,leg]
    refine ⟨by unfold Fits;simp only [left];omega,?_,?_⟩
    · rw [List.length_append,before_len];simp [left];omega
    change (IBLP.line (before i ++ _) (left i+4)).father ≤ left i+3
    rw [IBLP.line,List.getElem?_append_right (by rw [before_len];omega),before_len,
      show left i+4-1-(left i+3)=0 by omega];exact le_rfl

theorem format (i : ℕ) : op (op top 3) (i+2) = state (preRows i) (foot i) (left i) := by
  rw [children,blocks_next,←List.append_assoc]
  change before i ++ five (left i) = _
  cases i with
  | zero => rw [before,Next.Twin.first,Next.Twin.blocks,List.append_nil,state,preRows,start,List.append_assoc,List.append_assoc,List.append_assoc];rfl
  | succ i =>
    rw [before,blocks_next,←List.append_assoc,state,preRows,foot,
      show left (i+1)=left i+5 by unfold left;omega]
    change before i ++ five (left i) ++ _ = _
    simp only [List.append_assoc,five,unit,List.cons_append,List.nil_append];rfl

def grid (i j : ℕ) := preRows i ++ repeatRows (foot i) (left i) (j+2)

theorem actual (i j : ℕ) : op (op (op top 3) (i+2)) (j+2) = grid i j := by
  obtain ⟨g,l,h⟩ := ok i
  rw [format];exact state_op g l h j

#print axioms clean
#print axioms state_op
#print axioms format
#print axioms actual
end Cross
end
end OrdinalBridge.TbmsLower.Higher.Multi.Reach
