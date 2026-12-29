import FerryScan

/-! The active row reaches back one line into the preceding unit. Retain its three low points. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Further.Ferry
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open Next.Twin
open scoped Ordinal
noncomputable section
variable {a b h c : ℕ} {V : Diagram}

def band (a b h c : ℕ) : Diagram := ⟨3,[a,b,h,c,c+2],[]⟩ :: Reach.pack c (c+2) (c+2)

def ribbon (a b h c : ℕ) : ℕ → Diagram
  | 0 => []
  | n+1 => band a b h c ++ ribbon a b h (c+5) n

theorem ribbon_next (a b h c n : ℕ) : ribbon a b h c (n+1) = ribbon a b h c n ++ band a b h (c+5*n) := by
  induction n generalizing c with
  | zero => simp [ribbon]
  | succ n ih =>
    rw [ribbon.eq_2 a b h c (n+1),ih,ribbon.eq_2 a b h c n,List.append_assoc,show c+5+5*n=c+5*(n+1) by omega]

theorem ribbon_len (a b h c n : ℕ) : (ribbon a b h c n).length=5*n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [ribbon,List.length_append,ih,show (band a b h c).length = 5 by rfl];omega

theorem slide_band (l : V.length=c+1) (ha : a<c) (hb : b<c) (hh : h<c) :
    (band a b h c).map (pushLine (BranchCheck.move V (band a b h c) c (c+5))) = band a b h (c+5) := by
  let f := BranchCheck.move V (band a b h c) c (c+5)
  have low (x) (hx : x<c) : f x=x := if_pos hx
  have p : f c=c+5 := by unfold f BranchCheck.move;split_ifs <;> omega
  have y (i) (hi : 2 ≤ i) : f (c+i)=c+5+i := by
    unfold f BranchCheck.move; rw [show (band a b h c).length=5 by rfl];split_ifs <;> omega
  change (band a b h c).map (pushLine f) = _
  simp only [band,Reach.pack,Reach.core,Reach.star,List.cons_append,List.nil_append,List.map_cons,
    List.map_nil,pushLine,low _ ha,low _ hb,low _ hh,p,y 2 le_rfl,y 3 (by decide),y 4 (by decide),
    y 5 (by decide),y 6 (by decide)]

theorem ribbon_blocks (l : V.length=c+1) (ha : a<c) (hb : b<c) (hh : h<c) (n : ℕ) :
    BranchCheck.blocks V (band a b h c) c (c+5) n = V ++ ribbon a b h c (n+1) := by
  induction n generalizing V c with
  | zero => simp [BranchCheck.blocks,ribbon]
  | succ n ih =>
    rw [BranchCheck.blocks,slide_band l ha hb hh,show (band a b h c).length=5 by rfl,
      ribbon.eq_2 a b h c (n+1),←List.append_assoc]
    exact ih (by rw [List.length_append,l];rfl) (by omega) (by omega) (by omega)

theorem band_ok (l : V.length=c+1) (hh : h<c)
    (p : Path IBLP.D (V ++ band a b h c)) : ∀ r ∈ band a b h c, StepUp.RowOK c (V.length+1) r := by
  change Path IBLP.D (V ++ ([_] ++ Reach.pack c (c+2) (c+2))) at p
  rw [←List.append_assoc] at p
  refine List.forall_mem_cons.mpr ⟨⟨by simp,fun _ => .inl hh⟩,?_⟩
  exact Reach.pack_band (by omega) (by omega) (by rw [List.length_append,l];rfl) p

theorem band_op (l : V.length=c+1) (ha : a<c) (hb : b<c) (hh : h<c)
    (p : Path IBLP.D (V ++ band a b h c ++ [r4 c])) (n : ℕ) :
    op (V ++ band a b h c ++ [r4 c]) (n+2) = V ++ ribbon a b h c (n+2) := by
  have e : V ++ band a b h c ++ [r4 c] = BranchCheck.panel V (band a b h c) c (c+5) (some (c+3)) := by
    rw [BranchCheck.panel,List.length_append,l];rfl
  have o := band_ok l hh (p.trans (Path.append _ _))
  rw [e] at p ⊢
  rw [BranchCheck.step p (by omega) (by omega) (by rw [List.length_append,l];exact Nat.le_succ _) (by simp;omega) o,
    ribbon_blocks l ha hb hh]

def atRow (i : ℕ) := 7+5*i
def prior (i : ℕ) := base ++ repeatRows 7 i
def left : ℕ → ℕ
  | 0 => 0
  | i+1 => atRow i
def right : ℕ → ℕ
  | 0 => 1
  | i+1 => atRow i + 2
def center : ℕ → ℕ
  | 0 => 5
  | i+1 => atRow i + 3
def before : ℕ → Diagram
  | 0 => Q
  | i+1 => prior i ++ Reach.pack (atRow i) (atRow i+2) (atRow i+2)

def strip (i n : ℕ) := before i ++ ribbon (left i) (right i) (center i) (atRow i) n
def cell (i j : ℕ) := strip i (j+2)

set_option maxRecDepth 16384

theorem prior_next (i : ℕ) : prior (i+1) = prior i ++ unit (atRow i) := by
  rw [prior,repeat_next,←List.append_assoc];rfl

theorem prior_len (i : ℕ) : (prior i).length = atRow i+2 := by
  induction i with
  | zero => rw [prior,repeatRows,List.append_nil];exact base_len
  | succ i ih => rw [prior_next,List.length_append,ih,show (unit (atRow i)).length = 5 by rfl];unfold atRow;omega

theorem before_len (i : ℕ) : (before i).length = atRow i+1 := by
  cases i with
  | zero => rw [before,Marked.address];rfl
  | succ i => rw [before,List.length_append,prior_len,show (Reach.pack ..).length=4 by rfl];unfold atRow;omega

theorem prior_eq (i : ℕ) : prior i = before i ++ [⟨3,[left i,right i,center i,atRow i,atRow i+2],[]⟩] := by
  cases i with
  | zero => rw [prior,repeatRows,List.append_nil];rfl
  | succ i =>
    rw [prior_next,before,List.append_assoc,show atRow (i+1)=atRow i+5 by unfold atRow;omega];rfl

theorem row_eq (i : ℕ) : row i = before i ++ band (left i) (right i) (center i) (atRow i) ++ [r4 (atRow i)] := by
  change prior (i+1) = _
  rw [prior_next,prior_eq,List.append_assoc,List.append_assoc];rfl

theorem row_op (i j : ℕ) : op (row i) (j+2) = cell i j := by
  have p := row_path i
  rw [row_eq] at p ⊢
  exact band_op (before_len i) (by cases i <;> simp [left,atRow])
    (by cases i <;> simp [right,atRow];omega) (by cases i <;> simp [center,atRow];omega) p j

theorem cell_path (i j : ℕ) : Path IBLP.D (cell i j) := by
  rw [←row_op];exact (row_path i).next _ ((sound030.ofPath (row_path i)).always _)

theorem strip_next (i n : ℕ) : strip i (n+1) = strip i n ++ band (left i) (right i) (center i) (atRow i+5*n) := by
  rw [strip,ribbon_next,←List.append_assoc];rfl

theorem strip_len (i n : ℕ) : (strip i n).length = atRow i + 5*n + 1 := by
  rw [strip,List.length_append,before_len,ribbon_len];omega

theorem cell_row (i j : ℕ) : R (cell i j) < R (row i) := by
  rw [←row_op];exact step_lt (sound030.ofPath (row_path i)) ⟨by rw [row_eq];simp,_,rfl⟩

theorem cell_strict (i j : ℕ) : R (cell i j) < R (cell i (j+1)) := by
  have p := sound030.ofPath (cell_path i (j+1))
  rw [cell,strip_next i (j+2)] at p
  rw [cell.eq_def i (j+1),strip_next i (j+2)]
  exact proper_lt p (List.prefix_append ..) (by simp [cell,band])

theorem row_rank (i : ℕ) : R (row i) = ⨆ j, R (cell i j) := by
  rw [expand_lim (sound030.ofPath (row_path i)) (by rw [row_eq,lastLine];exact Nat.zero_lt_succ _)]
  simp_rw [row_op]

#print axioms slide_band
#print axioms ribbon_blocks
#print axioms band_ok
#print axioms band_op
#print axioms row_eq
#print axioms row_op
#print axioms cell_strict
#print axioms row_rank
end
end OrdinalBridge.TbmsLower.Higher.Multi.Further.Ferry
