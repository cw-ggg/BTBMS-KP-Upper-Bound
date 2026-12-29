import R4TbmsRewind

/-! The third packet line controls exactly two final rows. A further [1]
    replaces the global lead by a two-point latch on those same rows. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
open IBLP IBLP.WF030 IBLP.Shift Ordinal TBMS.PTO Marked Nested Further.Ferry Next.Twin
open scoped Ordinal
noncomputable section
set_option maxRecDepth 16384
variable {i j : ℕ}

def trunk (i : ℕ) := Further.Ferry.prior i ++ [r0 (atRow i),r1 (atRow i)]
def pair (i : ℕ) := [r2 (atRow i),r3 (atRow i)]
def latchAt (i : ℕ) := TR.latch (trunk i) (pair i)

theorem trunk_len (i : ℕ) : (trunk i).length = atRow i+4 := by
  rw [trunk,List.length_append,prior_len];rfl

theorem pair_len (i : ℕ) : (trunk i ++ pair i).length = atRow i+6 := by
  rw [List.length_append,trunk_len];rfl

theorem pair_eq (i : ℕ) : trunk i ++ pair i = before (i+1) := by
  rw [trunk,List.append_assoc,before];rfl

theorem shape (i : ℕ) : target i = trunk i ++ pair i ++
    lead 5 ((trunk i).length+1) (trunk i ++ pair i).length := by
  rw [trunk_len,pair_len,pair_eq];rfl

theorem permission (i : ℕ) : Path IBLP.D (trunk i ++ pair i) := by
  have p := target_path i
  rw [shape] at p;exact p.trans (Path.append ..)

def joint (i : ℕ) := TR.socket (trunk i) (pair i) (sound030.ofPath (permission i)).rows (by simp [pair])

theorem target_op (i j : ℕ) : op (target i) (j+2) = (joint i).rep (j+2) := by
  have p := target_path i
  rw [shape] at p ⊢
  exact Forest.head_op (.triple _ _ _ (Nat.zero_lt_succ _)) (by simp [pair])
    (sound030.ofPath (permission i)).rows p j

theorem point_one (i : ℕ) : op (target i) 1 = latchAt i := by
  have ok : OK (before (i+1)) (ctrl i 0) := target_path i
  obtain ⟨s,d⟩ := ok.rewind (by change 0 < 1;decide)
  have a : IBLP.line (before (i+1)) 1 = ⟨1,[0,1],[]⟩ := by
    rw [lineInitial (earlier (Nat.zero_le i)) (by rw [prior_len];omega) (by decide),
      Further.Ferry.prior,repeatRows,List.append_nil,Further.Ferry.base,Reach.Cross.start,Marked.address];rfl
  have b : takeRow (before (i+1)) (ctrl i 0) = TR.link (atRow i+5) (atRow i+7) := by
    rw [takeRow,show (ctrl i 0).pivot=1 from rfl,a,transfer,List.length_append,List.length_singleton,
      before_len,show atRow (i+1)+1+1=atRow i+7 by unfold atRow;omega]
    change Line.mk 1 [atRow i+5,1+(atRow i+7-1)] [] = _
    rw [show 1+(atRow i+7-1)=atRow i+7 by omega];rfl
  rw [target,turn,d.act,d.small (by rw [show (ctrl i 0).pivot=1 from rfl,a]),b,
    latchAt,TR.latch,trunk_len,pair_len,pair_eq]

theorem latch_word (i : ℕ) : run op (row i) (List.replicate (i+2) 1) = latchAt i := by
  rw [List.replicate_succ',run,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact (congrArg (op · 1) (target_word _)).trans (point_one _)

theorem latch_path (i : ℕ) : Path IBLP.D (latchAt i) := by
  rw [←latch_word];exact below_run (row_path i) _

theorem latch_op (i j : ℕ) : op (latchAt i) (j+2) = TR.series (trunk i) (pair i) (j+2) :=
  TR.full_latch (latch_path i) _

theorem copy_pair (i j : ℕ) : TR.tile (trunk i) (pair i) j =
    let c := atRow i
    let m := c+5+j*2
    [⟨3,[c,c+2,c+3,c+4,m],[]⟩,⟨3,[c,c+2,c+3,c+4,m,m+1],[m]⟩] := by
  rw [TR.tile,trunk_len,show (pair i).length=2 from rfl]
  simp [TR.slide,pair,r2,r3,pushLine,show atRow i+6+j*2=atRow i+5+j*2+1 by omega]

theorem latch_target (i : ℕ) : R (latchAt i) < R (target i) := by
  rw [←point_one];exact step_lt (sound030.ofPath (target_path i)) ⟨by simp [target,turn],1,rfl⟩

theorem jump (i j : ℕ) : R (row i) < R (op (latchAt (i+1)) (j+2)) := by
  have p := (sound030.ofPath (latch_path (i+1))).next (j+2)
  have l : row i <+: trunk (i+1) := List.prefix_append ..
  have h : trunk (i+1) <+: TR.series (trunk (i+1)) (pair (i+1)) (j+2) := by
    generalize j+2 = n
    induction n with
    | zero => exact List.prefix_rfl
    | succ _ ih => rw [TR.series];exact ih.trans (List.prefix_append ..)
  rw [latch_op] at p ⊢
  apply proper_lt p (l.trans h)
  intro e
  have a := h.length_le
  rw [←e] at a
  change (trunk (i+1)).length ≤ (Further.Ferry.prior (i+1)).length at a
  rw [trunk_len,prior_len] at a;omega

theorem chain (i j : ℕ) : R (op (latchAt i) (j+2)) < R (latchAt i) ∧ R (latchAt i) < R (target i) ∧
    R (target i) < R (row i) ∧ R (row i) < R (op (latchAt (i+1)) (j+2)) :=
  ⟨step_lt (sound030.ofPath (latch_path i)) ⟨by simp [latchAt,TR.latch],_,rfl⟩,
    latch_target i,target_lt i,jump i j⟩

theorem diagonal (f : ℕ → ℕ) :
    R Next.Twin.first = ⨆ i, R (TR.series (trunk i) (pair i) (f i+2)) := by
  rw [exact_first]
  simp_rw [←latch_op]
  refine le_antisymm (Ordinal.iSup_le_iff.mpr fun i => (jump i (f (i+1))).le.trans
    (Ordinal.le_iSup (fun j => R (op (latchAt j) (f j+2))) (i+1))) ?_
  apply Ordinal.iSup_le_iff.mpr
  intro i
  obtain ⟨a,b,c,_⟩ := chain i (f i)
  exact (a.trans (b.trans c)).le.trans (Ordinal.le_iSup (fun j => R (row j)) i)

theorem fixed_pair : R Next.Twin.first < type Before ↔
    ∃ n, ∀ i, R (TR.series (trunk i) (pair i) 2) < Tower.rank n := by
  rw [diagonal (fun _ => 0)]
  constructor
  · intro h
    obtain ⟨n,l⟩ := Tower.exists_gt (h.trans_eq native_delta)
    exact ⟨n,fun i => (Ordinal.le_iSup _ i).trans_lt l⟩
  rintro ⟨n,l⟩
  exact ((Ordinal.iSup_le_iff.mpr fun i => (l i).le).trans_lt (Tower.below n)).trans_eq native_delta.symm

theorem literal_pair (f : ℕ → ℕ) : let F := fromLimit 0 [2,1,1,1,1,1,1,1,2,3,0]
    R F = ⨆ i, R (op (run op (op F (i+2)) (List.replicate (i+2) 1)) (f i+2)) := by
  change R (op (op top 3) 0) = ⨆ i, R (op (run op (op (op (op top 3) 0) (i+2)) (List.replicate (i+2) 1)) (f i+2))
  simp only [first_address,Further.Ferry.actual,latch_word,latch_op];exact diagonal _

/-- Even with h fixed at 5 and no extra material after the packet,
    the exceptional terminals exhaust the whole rank of F. -/
theorem fence_exact (α : Ordinal.{0}) : Fence (R Next.Twin.first) α ↔ R Next.Twin.first ≤ α := by
  constructor
  · intro g
    rw [exact_target]
    exact Ordinal.iSup_le_iff.mpr fun i => g _ (target_path i) ((target_lt i).trans (below i)) (target_gate i)
  exact fun h _ _ l _ => l.le.trans h

theorem bare_only (α : Ordinal.{0}) : Fence (R Next.Twin.first) α ↔ ∀ i, R (target i) ≤ α := by
  rw [fence_exact,exact_target,Ordinal.iSup_le_iff]

/-- The two-row test also separates equality from strict domination.
    The indices on the two sides of the cofinality clause are independent. -/
theorem pair_test : let P := fun i => R (TR.series (trunk i) (pair i) 2)
    (R Next.Twin.first = type Before ↔
      (∀ i, ∃ n, P i < Tower.rank n) ∧ (∀ n, ∃ i, Tower.rank n < P i)) ∧
    (type Before < R Next.Twin.first ↔ ∃ i, ∀ n, Tower.rank n < P i) := by
  let P := fun i => R (TR.series (trunk i) (pair i) 2)
  have eq : R Next.Twin.first = ⨆ i, P i := diagonal (fun _ => 0)
  have lo (i : ℕ) : P i < R Next.Twin.first := by
    unfold P;rw [←latch_op]
    obtain ⟨a,b,c,_⟩ := chain i 0
    exact a.trans (b.trans (c.trans (below i)))
  have up (i : ℕ) : Tower.rank i < type Before := (Tower.below i).trans_eq native_delta.symm
  have tall (i : ℕ) : (∀ n, Tower.rank n < P i) → type Before ≤ P i := by
    intro h
    change tbmsType ≤ _
    rw [native_delta,Tower.delta];exact Ordinal.iSup_le_iff.mpr (fun n => (h n).le)
  constructor
  · constructor
    · intro h
      exact ⟨fun i => Tower.exists_gt (((lo i).trans_eq h).trans_eq native_delta),
        fun n => Ordinal.lt_iSup_iff.mp (((up n).trans_eq h.symm).trans_eq eq)⟩
    rintro ⟨a,b⟩
    apply le_antisymm
    · rw [eq]
      apply Ordinal.iSup_le_iff.mpr
      intro i;obtain ⟨n,l⟩ := a i;exact (l.trans (up n)).le
    change tbmsType ≤ _
    rw [native_delta,Tower.delta]
    apply Ordinal.iSup_le_iff.mpr
    intro n;obtain ⟨i,l⟩ := b n;exact (l.trans (lo i)).le
  constructor
  · intro h
    obtain ⟨i,l⟩ := Ordinal.lt_iSup_iff.mp (h.trans_eq eq)
    exact ⟨i,fun n => (up n).trans l⟩
  rintro ⟨i,h⟩;exact (tall i h).trans_lt (lo i)

#print axioms fence_exact
#print axioms bare_only
#print axioms pair_test
#print axioms target_op
#print axioms point_one
#print axioms latch_word
#print axioms latch_op
#print axioms copy_pair
#print axioms chain
#print axioms diagonal
#print axioms fixed_pair
#print axioms literal_pair
end
end OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
