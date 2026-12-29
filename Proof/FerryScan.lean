import Ferry

/-! Period-one openings. Compute the scan, including the first copy from F. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Further.Ferry
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open Next.Twin
open scoped Ordinal
noncomputable section
variable {c : ℕ} {V : Diagram}

theorem dry_unit (l : V.length=c+2) : Reach.Dry V (unit c) := by
  have r : Reach.Dry V (Reach.bare c (c+2) (c+2) 0) :=
    Reach.bare_dry l (by omega) le_rfl _
  have g : Reach.Dry V (Reach.full c (c+2) (c+2) 0) := by
    refine r.join (Reach.Dry.line ?_ (Reach.lip_guard l))
    intro n
    apply empty_mark _ _ (m:=c+5) rfl
    simp [Reach.lip,Reach.pin,List.pairwise_cons];omega
  change Reach.Dry V (Reach.full c (c+2) (c+2) 0 ++ [r4 c])
  exact g.join (Reach.Dry.line (fun _ => rfl) (Reach.anchor l))

theorem clean (l : V.length=c+2) (n : ℕ) : Reach.Dry V (repeatRows c n) := by
  induction n generalizing V c with
  | zero => intro b T;simp [repeatRows]
  | succ n ih =>
    rw [repeatRows]
    exact (dry_unit l).join (ih (by rw [List.length_append,l];rfl))

theorem state_op (l : V.length=c+2) (n : ℕ) : op (state V c) (n+2) = V ++ repeatRows c (n+2) := by
  rw [expand_op (by rw [state,lastLine];exact Nat.zero_lt_succ _),expand,many l,List.dropLast_concat,
    repeatRows.eq_2 c (n+1),←List.append_assoc,show (state V c).length-1=(V ++ unit c).length by simp [state],
    List.drop_left,show (state V c).dropLast=V++unit c by rw [state,List.dropLast_concat]]
  exact (clean (by rw [List.length_append,l];rfl) _).finish _

theorem repeat_next (c n : ℕ) : repeatRows c (n+1) = repeatRows c n ++ unit (c+5*n) := by
  induction n generalizing c with
  | zero => simp [repeatRows]
  | succ n ih =>
    rw [repeatRows.eq_2 c (n+1),ih,repeatRows.eq_2 c n,List.append_assoc,show c+5+5*n=c+5*(n+1) by omega]
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def base := Reach.Cross.start
def row (i : ℕ) := base ++ repeatRows 7 (i+1)

theorem first_address : op (op top 3) 0 = Next.Twin.first := by rw [next_window,Next.Twin.first,Marked.address];cbv

theorem base_len : base.length=7+2 := by rw [base,Reach.Cross.start,Marked.address];rfl

theorem first_path : Path IBLP.D Next.Twin.first := by
  rw [←first_address];exact path_three.next _ ((sound030.ofPath path_three).always _)

theorem initial : copy Next.Twin.first = state base 7 := by rw [Next.Twin.first,base,Reach.Cross.start,Marked.address];cbv

theorem raw (i : ℕ) : copies Next.Twin.first (i+1) = row i ++ [r5 (7+5*i)] := by
  rw [Link.copies_tail,initial];exact many base_len i

theorem first_pos : 0 < (active Next.Twin.first).pivot := by rw [Next.Twin.first,Marked.address]; decide

theorem actual (i : ℕ) : op Next.Twin.first (i+2) = row i := by
  rw [expand_op first_pos,expand,raw,List.dropLast_concat,
    show Next.Twin.first.length-1=base.length by rw [base_len,Next.Twin.first,Marked.address];rfl,
    show Next.Twin.first.dropLast=base by rw [base,Reach.Cross.start,Next.Twin.first,Marked.address];rfl,row,List.drop_left]
  exact (clean base_len _).finish _

theorem row_path (i : ℕ) : Path IBLP.D (row i) := by
  rw [←actual];exact first_path.next _ ((sound030.ofPath first_path).always _)

theorem below (i : ℕ) : R (row i) < R Next.Twin.first := by
  rw [←actual];exact step_lt (sound030.ofPath first_path) ⟨by simp [Next.Twin.first],_,rfl⟩

theorem strict (i : ℕ) : R (row i) < R (row (i+1)) := by
  have p := sound030.ofPath (row_path (i+1))
  rw [row,repeat_next 7 (i+1),←List.append_assoc] at p
  rw [row.eq_def (i+1),repeat_next 7 (i+1),←List.append_assoc]
  exact proper_lt p (List.prefix_append ..) (by simp [row,unit])

theorem exact_first : R Next.Twin.first = ⨆ i, R (row i) := by
  rw [expand_lim (sound030.ofPath first_path) first_pos];simp_rw [actual]

#print axioms dry_unit
#print axioms clean
#print axioms state_op
#print axioms initial
#print axioms raw
#print axioms actual
#print axioms strict
#print axioms exact_first
end
end OrdinalBridge.TbmsLower.Higher.Multi.Further.Ferry
