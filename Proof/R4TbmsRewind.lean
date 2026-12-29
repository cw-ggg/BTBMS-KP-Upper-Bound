import R4TbmsInterval

/-! At fixed depth i, repeated [1] reads all earlier controlling triples.
    The high pair stays in place and the final control is global. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
open IBLP IBLP.WF030 IBLP.Shift Ordinal TBMS.PTO Marked Nested Further.Ferry
open scoped Ordinal
noncomputable section
set_option maxRecDepth 16384
variable {i k : ℕ}

def ctrl (i k : ℕ) : Line := ⟨3,[left k,right k,center k,atRow i+5,atRow i+7],[]⟩
def turn (i k : ℕ) := before (i+1) ++ [ctrl i k]

theorem turn_start (i : ℕ) : turn i (i+1) = row i := by
  change _ = Further.Ferry.prior (i+1)
  rw [prior_eq,turn,show atRow (i+1) = atRow i+5 by unfold atRow;omega];rfl

theorem earlier (e : k ≤ i) : Further.Ferry.prior k <+: before (i+1) := by
  have h : Further.Ferry.prior k <+: Further.Ferry.prior i := by
    induction i, e using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ i _ ih => rw [prior_next];exact ih.trans (List.prefix_append ..)
  rw [before];exact h.trans (List.prefix_append ..)

theorem pivot_line (e : k ≤ i) : IBLP.line (before (i+1)) (atRow k+2) =
    ⟨3,[left k,right k,center k,atRow k,atRow k+2],[]⟩ := by
  rw [lineInitial (earlier e) (prior_len _).ge (by omega),prior_eq,
    lineApp _ _ (before_len k) 0];rfl

theorem center_bound (e : k ≤ i) : (IBLP.line (before (i+1)) (center k)).father ≤ right k := by
  rw [lineInitial (earlier e) (by rw [prior_len];cases k <;> simp [atRow,center])
    (by cases k <;> simp [center])]
  cases k with
  | zero => rw [Further.Ferry.prior,repeatRows,List.append_nil,Further.Ferry.base,Reach.Cross.start,Marked.address];exact le_rfl
  | succ k => rw [prior_next,center,lineApp _ _ (prior_len k) 0];exact le_rfl

theorem ctrl_move (e : k ≤ i) :
    takeRow (before (i+1)) (ctrl i (k+1)) = ctrl i k := by
  let f := (ctrl i (k+1)).ap (atRow i+7)
  have lk : left k < atRow k := by cases k <;> simp [left,atRow]
  have rk : right k < atRow k := by cases k <;> simp [right,atRow];omega
  have ck : center k < atRow k := by cases k <;> simp [center,atRow];omega
  have m : (ctrl i (k+1)).minPt=atRow k := rfl
  have p : (ctrl i (k+1)).pivot=atRow k+2 := rfl
  have low (x) (h : x < atRow k) : f x=x := if_pos h
  have high : f (atRow k+2)=atRow i+7 := by
    unfold f;rw [Line.ap,m,p,if_neg (by omega),if_pos le_rfl];unfold atRow;omega
  have mid : f (atRow k)=atRow i+5 := by
    unfold f;rw [Line.ap,m,p,if_neg (by omega),if_neg (by omega)]
    simp [ctrl,left,Line.atN]
  rw [takeRow,p,pivot_line e,transfer,List.length_append,List.length_singleton,before_len,
    show atRow (i+1)+1+1=atRow i+7 by unfold atRow;omega]
  simp only [List.map_cons,List.map_nil,List.filter_nil,show (ctrl i (k+1)).ap (atRow i+7) = f from rfl,
    low _ lk,low _ rk,low _ ck,mid,high]
  rfl

theorem read_one (e : k ≤ i) (p : Path IBLP.D (turn i (k+1))) :
    op (turn i (k+1)) 1 = turn i k := by
  have ok : OK (before (i+1)) (ctrl i (k+1)) := p
  obtain ⟨s,d⟩ := ok.rewind (by change 0 < atRow k + 2;omega)
  have g : IBLP.gap (before (i+1)) (ctrl i k) = [] := noGap (center_bound e)
  rw [turn,d.act,d.first,ctrl_move e,g,nativeEmpty];rfl

theorem read_many (e : k ≤ i+1) :
    run op (row i) (List.replicate k 1) = turn i (i+1-k) := by
  induction k with
  | zero => exact (turn_start _).symm
  | succ k ih =>
    have h := ih (by omega)
    rw [show i+1-k=i+1-(k+1)+1 by omega] at h
    have p := below_run (row_path i) (List.replicate k 1)
    rw [h] at p
    rw [List.replicate_succ',run,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact (congrArg (op · 1) h).trans (read_one (by omega) p)

/-- A cofinal sequence of *bare*, local-packet gates. -/
def target (i : ℕ) := turn i 0

theorem target_eq (i : ℕ) : target i =
    Further.Ferry.prior i ++ Reach.pack (atRow i) (atRow i+2) (Further.Ferry.prior i).length ++
      lead 5 ((Further.Ferry.prior i).length+3) ((Further.Ferry.prior i).length+4) := by
  rw [target,turn,before,prior_len];rfl

theorem target_gate (i : ℕ) : Gate (target i) := by
  rw [target_eq]
  refine ⟨Further.Ferry.prior i,Reach.pack (atRow i) (atRow i+2) (Further.Ferry.prior i).length,atRow i,atRow i+2,5,List.prefix_rfl,.inr ⟨by decide,?_,by omega,?_⟩,?_⟩
  · unfold atRow;omega
  · exact (prior_len _).ge
  rw [List.length_append,show (Reach.pack ..).length=4 by rfl]

theorem target_word (i : ℕ) : run op (row i) (List.replicate (i+1) 1) = target i := by
  rw [read_many le_rfl,Nat.sub_self];rfl

theorem target_path (i : ℕ) : Path IBLP.D (target i) := by
  rw [←target_word];exact below_run (row_path i) _

theorem target_lt (i : ℕ) : R (target i) < R (row i) := by
  have p : Path (row i) (target i) := (sound030.ofPath (row_path i)).paths.mp ⟨_,target_word _⟩
  exact des_lt (sound030.ofPath (row_path i)) ((pathCases p).resolve_left
    fun h => row_not_gate i (h.symm ▸ target_gate i))

theorem lt_target (i : ℕ) : R (row i) < R (target (i+1)) := by
  have p := sound030.ofPath (target_path (i+1))
  rw [target_eq,List.append_assoc] at p ⊢
  change R (Further.Ferry.prior (i+1)) < _
  exact proper_lt p (List.prefix_append ..) (by simp [lead])

theorem exact_target : R Next.Twin.first = ⨆ i, R (target i) := by
  rw [exact_first]
  refine le_antisymm (Ordinal.iSup_le_iff.mpr fun i => (lt_target i).le.trans
    (Ordinal.le_iSup (fun j => R (target j)) (i+1))) ?_
  exact Ordinal.iSup_le_iff.mpr fun i => (target_lt i).le.trans (Ordinal.le_iSup (fun j => R (row j)) i)

theorem strict_target : StrictMono (fun i => R (target i)) :=
  strictMono_nat_of_lt_succ fun i => (target_lt i).trans (lt_target i)

theorem exact_word : let F := fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0]
                     R F = ⨆ i, R (run op (op F (i+2)) (List.replicate (i+1) 1)) := by
  change R (op (op top 3) 0) = ⨆ i, R (run op (op (op (op top 3) 0) (i+2)) (List.replicate (i+1) 1))
  simp only [first_address,Further.Ferry.actual,target_word];exact exact_target

#print axioms center_bound
#print axioms ctrl_move
#print axioms read_one
#print axioms read_many
#print axioms target_gate
#print axioms target_eq
#print axioms target_word
#print axioms strict_target
#print axioms exact_target
#print axioms exact_word
end
end OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
