import R5PosIterLadder
/-! 第 34 和 16 格的第九、十行及下一重极限前缀。 -/
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 25000000
noncomputable section
namespace R5Pos.IterGraph
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
open R5Pos.Iter (eps zetaAbove zetaLimit)
open IBLP.Shift.TR (latch series)
open scoped Ordinal
variable {X A Y : Diagram}

def path1 (A : Diagram) (j : ℕ) := run op A (List.replicate j 1)

theorem descend {j : ℕ} (p : Path D Y) (q : Path D X) (u : A <+: op Y j)
    {m : ℕ} (lo : R (path1 A m) ≤ R X) (hi : R X < R Y) :
    ∃ i ≤ m, path1 A i <+: X ∧ (i = 0 ∨ R X < R (path1 A (i-1))) := by
  have h := (p.next j ((sound030.ofPath p).always _)).trans (Path.ofPrefix u)
  classical
  have ex : ∃ i, R (path1 A i) ≤ R X := ⟨m,lo⟩
  let i := Nat.find ex
  have v := Nat.find_spec ex
  refine ⟨i,Nat.find_min' ex lo,?_⟩
  change R (path1 A i) ≤ R X at v
  have r : 0 < i → R X < R (path1 A (i-1)) := by
    intro a;exact lt_of_not_ge (Nat.find_min ex (show i-1 < i by omega))
  clear_value i
  cases i with
  | zero => exact ⟨Window.edge p q h u v hi,.inl rfl⟩
  | succ i =>
    have l := r (by omega)
    have a : path1 A (i+1) = op (path1 A i) 1 := by simp only [path1,run,List.replicate_succ',List.foldl_append];rfl
    exact ⟨Window.edge (below_run h (List.replicate i 1)) q (below_run h (List.replicate (i+1) 1))
      (j:=1) (by change path1 A (i+1) <+: op (path1 A i) 1;rw [a]) v l,.inr l⟩

def front (A : Diagram) := closedTop A ++ [⟨1,[7,8,9],[]⟩]
def next (A : Diagram) := crown A ++ [⟨1,[7,9,10],[]⟩]

def Frame (A Y : Diagram) := front A <+: op Y 2 ∧ path1 (front A) 4 = crown A ∧
    next A <+: op (path1 (front A) 3) 2 ∧ path1 (next A) 2 = ladder A

theorem U_frame : Frame U (cut 33) := by
  refine ⟨List.prefix_iff_eq_take.mpr ?_,?_,List.prefix_iff_eq_take.mpr ?_,?_⟩ <;> cbv

theorem P_frame : Frame P (cut 15) := by
  refine ⟨List.prefix_iff_eq_take.mpr ?_,?_,List.prefix_iff_eq_take.mpr ?_,?_⟩ <;> cbv

theorem path_front (p : Path D Y) (h : Frame A Y) (i : ℕ) : Path D (path1 (front A) i) :=
  below_run ((p.next 2 ((sound030.ofPath p).always _)).trans (Path.ofPrefix h.1)) _

theorem path_next (p : Path D Y) (h : Frame A Y) (i : ℕ) : Path D (path1 (next A) i) := by
  have q := path_front p h 3
  exact below_run ((q.next 2 ((sound030.ofPath q).always _)).trans (Path.ofPrefix h.2.2.1)) _

theorem bands (p : Path D Y) (h : Frame A Y) (ne : A ≠ []) (ny : Y ≠ []) :
    Path D (crown A) ∧ Path D (ladder A) ∧
    (R A < total ↔ R (crown A) < total) ∧ (R A < total ↔ R (ladder A) < total) ∧
    R (crown A) < R (ladder A) ∧ R (ladder A) < R Y := by
  have q := path_next p h 2
  have c := path_front p h 4
  rw [h.2.1] at c
  have d := q
  rw [h.2.2.2] at d
  refine ⟨c,d,gap c ne,exclusion d ne,?_,?_⟩
  · rw [ladder_eq] at d ⊢
    exact proper_lt (sound030.ofPath d) (List.prefix_append ..) (by simp)
  rw [←h.2.2.2]
  have u := p.next 2 ((sound030.ofPath p).always _)
  have v := u.trans (Path.ofPrefix h.1)
  have r := path_front p h 3
  have t := r.next 2 ((sound030.ofPath r).always _)
  have s := t.trans (Path.ofPrefix h.2.2.1)
  apply lt_of_le_of_lt _ (step_lt (sound030.ofPath p) (Y:=op Y 2) ⟨ny,2,rfl⟩)
  apply Star.down u
  have e : Path (front A) (path1 (front A) 3) := (sound030.ofPath v).paths.mp ⟨_,rfl⟩
  have f : Path (next A) (path1 (next A) 2) := (sound030.ofPath s).paths.mp ⟨_,rfl⟩
  exact ((((Path.ofPrefix h.1).trans e).next 2 ((sound030.ofPath r).always _)).trans
    (Path.ofPrefix h.2.2.1)).trans f

def margin (X A : Diagram) := (∃ i ≤ 3, path1 (front A) i <+: X) ∨
    (∃ i ≤ 2, path1 (next A) i <+: X ∧ (i = 2 → ladder A ≠ X))

theorem nine (p : Path D Y) (q : Path D X) (h : Frame A Y) (ne : A ≠ []) (ny : Y ≠ [])
    (e : R X = total) (lo : R A < total) (hi : R X < R Y) : margin X A := by
  obtain ⟨_,_,a,b,_,_⟩ := bands p h ne ny
  have l := (a.mp lo).trans_eq e.symm
  rw [←h.2.1] at l
  obtain ⟨i,u,t,v⟩ := descend p q h.1 l.le hi
  by_cases m : i ≤ 3
  · exact .inl ⟨i,m,t⟩
  have k := v.resolve_left (by omega)
  rw [show i-1=3 by omega] at k
  have g := (b.mp lo).trans_eq e.symm
  obtain ⟨j,w,z,_⟩ := descend (path_front p h 3) q h.2.2.1
    (m:=2) (by rw [h.2.2.2];exact g.le) k
  exact .inr ⟨j,w,z,fun _ f => g.ne (congrArg R f)⟩

theorem gaps : (R U < total ↔ R (ladder U) < total) ∧
    (R P < total ↔ R (ladder P) < total) ∧
    R (crown U) < R (ladder U) ∧ R (ladder U) < R (cut 33) ∧
    R (crown P) < R (ladder P) ∧ R (ladder P) < R (cut 15) := by
  obtain ⟨_,_,_,a,b,c⟩ := bands (OrdinalBridge.reachable 33 (by decide)) U_frame (by decide) (by decide)
  obtain ⟨_,_,_,d,f,g⟩ := bands (OrdinalBridge.reachable 15 (by decide)) P_frame (by decide) (by decide)
  exact ⟨a,d,b,c,f,g⟩

theorem upper (q : Path D X) (e : R X = total) (lo : R U < total) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 34 ∧ i ≠ 17 ∧ i ≠ 18 ∧ X.take 7 = cut i ∧
        (i=34 → margin X U) ∧ (i=16 → margin X P) := by
  obtain ⟨i,a,b,h,k,c,_⟩ := DeepGraph.upper q e lo
  obtain ⟨Y,⟨s,r,_⟩,_⟩ := Graph.table lo
  have g := inside_of_rank s (lo.trans_eq r.symm) (r.trans_lt R5NewClock.ordinary_strict)
  have t := TR.same_rank g.path q (r.trans e.symm)
  obtain rfl := t
  obtain ⟨l,u⟩ := (rank_index_iff g i a (by omega)).mp c
  refine ⟨i,a,b,h,k,c,?_,?_⟩
  · rintro rfl
    exact nine (OrdinalBridge.reachable 33 (by decide)) q U_frame (by decide) (by decide) e lo u
  rintro rfl
  have y : R P < R (cut 16) :=
    (rank_lt_iff (OrdinalBridge.reachable 19 (by decide)) (OrdinalBridge.reachable 16 (by decide))).mpr (by decide)
  exact nine (OrdinalBridge.reachable 15 (by decide)) q P_frame (by decide) (by decide) e
    (y.trans_le (l.trans_eq e)) u

theorem seven (q : Path D X) (e : R X = total) :
    (∃ i : ℕ, i ≤ 11 ∧ X.take 7 = Window.low i ∧ (i=11 → nested.take 8 <+: X)) ∨ X = U ∨
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ 34 ∧ i ≠ 17 ∧ i ≠ 18 ∧ X.take 7 = cut i ∧
        (i=34 → margin X U) ∧ (i=16 → margin X P)) := by
  rcases lt_trichotomy total (R U) with a|a|a
  · obtain ⟨i,h,_,_,p,v⟩ := Window.below q e a
    exact .inl ⟨i,h,by rw [←Window.low_length i h];exact (List.prefix_iff_eq_take.mp p).symm,v⟩
  · exact .inr (.inl (TR.same_rank q Window.u_path (e.trans a)))
  exact .inr (.inr (upper q e a))


def frontRow : ℕ → Line
  | 0 => ⟨1,[7,8,9],[]⟩
  | 1 => ⟨3,[0,1,7,8,9],[]⟩
  | 2 => ⟨1,[8,9],[]⟩
  | _ => ⟨2,[0,1,7,9],[]⟩

def nextRow : ℕ → Line
  | 0 => ⟨1,[7,9,10],[]⟩
  | 1 => ⟨1,[9,10],[]⟩
  | _ => ⟨1,[7,10],[]⟩

theorem literal (a : A = U ∨ A = P) (h : margin X A) :
    (∃ i ≤ 3, closedTop A ++ [frontRow i] <+: X) ∨
    (∃ i ≤ 2, crown A ++ [nextRow i] <+: X ∧ (i = 2 → 10 < X.length)) := by
  rcases h with ⟨i,l,t⟩|⟨i,l,t,k⟩
  · refine .inl ⟨i,l,?_⟩
    have m : path1 (front A) i = closedTop A ++ [frontRow i] := by
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> rcases a with rfl|rfl <;> cbv
    rwa [←m]
  refine .inr ⟨i,l,?_,?_⟩
  · have m : path1 (next A) i = crown A ++ [nextRow i] := by
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> rcases a with rfl|rfl <;> cbv
    rwa [←m]
  rintro rfl
  have j : path1 (next A) 2 = ladder A := by rcases a with rfl|rfl <;> cbv
  rw [j] at t
  have len : (ladder A).length = 10 := by rcases a with rfl|rfl <;> rfl
  exact lt_of_not_ge (fun u => k rfl (t.eq_of_length_le (u.trans_eq len.symm)))

#print axioms gaps
#print axioms seven
#print axioms literal
end R5Pos.IterGraph
