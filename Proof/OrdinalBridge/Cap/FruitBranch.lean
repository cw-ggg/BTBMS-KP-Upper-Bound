import OrdinalBridge.Cap.FruitTower

/-! Iterate the original socket at the first point of Q's starred triple. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.More
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested Marked
open scoped Ordinal
noncomputable section

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def branch := run op (op top 3) [0,0,1,2,0]

theorem branch_path : Path IBLP.D branch := below_run Next.Twin.path_three _

theorem branch_eq : branch = Next.Upper.start ++ Reach.unitRows ++ lead 5 6 8 := by
  rw [branch,next_window,Marked.address];cbv

theorem unit_Q : Next.Upper.start ++ Reach.unitRows = Q := by rw [Marked.address];rfl

def port := socket Next.Upper.start Reach.unitRows
  (by rw [unit_Q];exact (sound030.ofPath Marked.path).rows) (by decide)

theorem port_eq (Y : Diagram) : port.join Y = blocks [Y] := by
  rw [port,Forest.join_eq,blocks,body,←List.append_assoc];rfl

theorem port_base : port.rep 1 = Q := by
  rw [Link.rep_next,show port.rep 0 = [] by rfl,Link.join_empty];exact unit_Q

theorem branch_op (n : ℕ) : op branch (n+2) = port.rep (n+2) := by
  have p := branch_path
  rw [branch_eq] at p ⊢
  exact Forest.head_op (.triple 5 6 8 (by decide)) (by decide) (by rw [unit_Q];exact (sound030.ofPath Marked.path).rows) p n

theorem rep_path (n : ℕ) : Path IBLP.D (port.rep (n+1)) := by
  cases n with
  | zero => rw [port_base];exact Marked.path
  | succ n => rw [←branch_op];exact branch_path.next _ ((sound030.ofPath branch_path).always _)

theorem grown_Q : Grown Q := by
  have h : Q = blocks [[]] := by rw [Marked.address];rfl
  have p := Marked.path
  rw [h] at p ⊢
  exact .join (by simp) (by simpa using (Seeded.nil (α:=0))) p

theorem rep_grown (n : ℕ) : Grown (port.rep (n+1)) := by
  induction n with
  | zero => rw [port_base];exact grown_Q
  | succ n ih =>
    have p := rep_path (n+1)
    rw [Link.rep_next port (n+1),port_eq] at p ⊢
    exact .join (by simp) (by simpa using ih) p

theorem rep_lt (n : ℕ) : R (port.rep (n+1)) < type Before := (rep_grown n).lt

theorem branch_lt (n : ℕ) : R (op branch (n+2)) < type Before := by
  rw [branch_op];exact rep_lt _

theorem extension (n : ℕ) : port.rep n <+: port.rep (n+1) ∧ (port.rep n).length < (port.rep (n+1)).length := by
  induction n with
  | zero => rw [port_base,Marked.address];exact ⟨List.nil_prefix,by decide⟩
  | succ n ih =>
    rw [Link.rep_next port (n+1),Link.rep_next port n] at *
    constructor
    · have mono (A B : Diagram) (h : A <+: B) : port.join A <+: port.join B := by
        obtain ⟨T,rfl⟩ := h
        simp only [Link.join,List.map_append,←List.append_assoc];exact List.prefix_append ..
      exact mono _ _ ih.1
    rw [Link.size,Link.size port (port.join (port.rep n))]
    exact Nat.add_lt_add_left ih.2 _

theorem branch_strict (n : ℕ) : R (op branch (n+2)) < R (op branch (n+3)) := by
  rw [branch_op n,branch_op (n+1)]
  have ex := extension (n+2)
  exact proper_lt (sound030.ofPath (rep_path (n+2))) ex.1 (fun e => ex.2.ne (congrArg List.length e))

theorem above_H : R Reach.H < R (op branch 2) := by
  have p := (sound030.ofPath branch_path).next 2
  rw [branch_op 0,Link.rep_next port 1,port_base,port_eq,Marked.address] at p ⊢
  rw [Reach.H_eq]
  exact proper_lt p (by exact ⟨(blocks ([(Forest.chain 1 ++ [control])])).drop 9,by decide⟩) (by decide)

theorem branch_rank : R branch = ⨆ n : ℕ, R (port.rep (n+2)) := by
  rw [expand_lim (sound030.ofPath branch_path) (by rw [branch_eq,lead,lastLine];exact Nat.zero_lt_succ _)]
  simp_rw [branch_op]

theorem static_branch {Z : Type} {R' : Z → Z → Prop} [IsWellOrder Z R']
    {L : ℕ → ℕ → Prop} [IsWellOrder ℕ L] (W : Static L R') (ha : ω+ω+(R four+1)+1 < type L) :
    R branch ≤ typein R' W.p := by
  have h : (0 : Ordinal.{0})+1 < type L := by
    rw [zero_add]
    exact one_lt_omega0.trans_le (le_self_add.trans (le_self_add.trans (le_self_add.trans ha.le)))
  rw [branch_rank]
  exact Ordinal.iSup_le_iff.mpr fun i => static_seeded W ha h (rep_grown (i+1))

theorem branch_stage : ∃ n, R branch < Tower.rank (n+1) ∧ ∀ Y, Grown Y → R Y < Tower.rank (n+1) := by
  obtain ⟨n,_,l,h⟩ := uniform
  rw [branch_rank]
  exact ⟨n,(Ordinal.iSup_le_iff.mpr fun i => h _ (rep_grown (i+1))).trans_lt l,
    fun _ g => (h _ g).trans_lt l⟩

theorem branch_small : R branch < type Before := by
  obtain ⟨n,h,_⟩ := branch_stage
  exact (h.trans (Tower.below _)).trans_eq native_delta.symm

theorem branch_seed : ∃ n, ∃ β < Tower.rank (n+1), R branch ≤ β ∧
    ∀ Y, Seeded (R branch) Y → R Y ≤ β := by
  obtain ⟨n,β,l,h⟩ := uniform_seeded branch_small
  exact ⟨n,β,l,h _ (.seed branch_path le_rfl),h⟩

#print axioms static_branch
#print axioms branch_seed
#print axioms rep_grown
#print axioms branch_op
#print axioms rep_lt
#print axioms branch_lt
#print axioms branch_strict
#print axioms above_H
#print axioms branch_rank
#print axioms branch_stage
#print axioms branch_small
end
end OrdinalBridge.TbmsLower.Higher.Multi.More
