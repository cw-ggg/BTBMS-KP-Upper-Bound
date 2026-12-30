import R5PosTowerGraph

/-! 横跨 03011 的统一七行分类及三个边格的第八行限制。 -/
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000
noncomputable section
namespace R5Pos.Window
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.Graph (total)
open R5Pos.TowerGraph (up)
variable {X Y A : Diagram} {i : ℕ}

def low (i : ℕ) := run op ((op U 2).take 7) (List.replicate i 1)
def ceiling (i : ℕ) := if i = 0 then U else low (i-1)

theorem u_path : Path D U := OrdinalBridge.reachable 37 (by decide)
theorem p_path (i : ℕ) : Path D (low i) :=
  below_run ((u_path.next 2 ((sound030.ofPath u_path).always _)).trans
    (Path.ofPrefix (List.take_prefix 7 _))) _

theorem edge (p : Path D Y) (q : Path D X) (r : Path D A) {j : ℕ} (f : A <+: op Y j)
    (l : R A ≤ R X) (h : R X < R Y) : A <+: X :=
  cell p q f (fun v => l.not_gt ((rank_lt_iff q r).mpr v)) ((rank_lt_iff q p).mp h)

theorem lower : R (nested.take 8) < total := by
  have a := Graph.bounds
  exact (Star.down np (Path.ofPrefix (List.take_prefix _ _))).trans_lt
    (a.1.trans (a.2.2.2.1.trans_lt a.2.2.2.2.2.1))

theorem low_bound : R (low 11) < total := by
  have f : low 11 <+: nested.take 8 := List.prefix_iff_eq_take.mpr (by cbv)
  exact (Star.down (np.trans (Path.ofPrefix (List.take_prefix _ _))) (Path.ofPrefix f)).trans_lt lower

theorem below (q : Path D X) (e : R X = total) (t : total < R U) :
    ∃ i : ℕ, i ≤ 11 ∧ R (low i) ≤ total ∧ total < R (ceiling i) ∧
      low i <+: X ∧ (i=11 → nested.take 8 <+: X) := by
  classical
  have b : ∃ i, R (low i) ≤ total := ⟨11,low_bound.le⟩
  let i := Nat.find b
  have l : R (low i) ≤ total := Nat.find_spec b
  have h : total < R (ceiling i) := by
    rw [ceiling];split
    · exact t
    exact lt_of_not_ge (Nat.find_min b (show i-1 < i by omega))
  refine ⟨i,Nat.find_min' b low_bound.le,l,h,?_,?_⟩
  · have h' : R X < R (ceiling i) := e.trans_lt h
    have l' : R (low i) ≤ R X := l.trans_eq e.symm
    clear_value i
    cases i with
    | zero => exact edge u_path q (p_path 0) (j:=2) (List.take_prefix _ _) l' h'
    | succ i =>
      have a : low (i+1) = op (low i) 1 := by simp only [low,run,List.replicate_succ',List.foldl_append];rfl
      exact edge (p_path i) q (p_path (i+1)) (j:=1) (a ▸ List.prefix_refl _) l' h'
  intro d
  rw [d] at h
  exact edge (p_path 10) q (np.trans (Path.ofPrefix (List.take_prefix _ _))) (j:=2)
    (List.prefix_iff_eq_take.mpr (by cbv)) (lower.le.trans_eq e.symm) (e.trans_lt h)

def top8 (A : Diagram) := A ++ [⟨1,[1,7],[]⟩,⟨1,[1,7,8],[]⟩]

theorem eight (q : Path D X) (p : Path D Y) (f : Path D (up A))
    (h : top8 A <+: op Y 2) (v : op (top8 A) 1 = up A)
    (lo : R (up A) < R X) (hi : R X < R Y) :
    top8 A <+: X ∨ (up A <+: X ∧ up A ≠ X) := by
  have r := (p.next 2 ((sound030.ofPath p).always _)).trans (Path.ofPrefix h)
  rcases le_or_gt (R (top8 A)) (R X) with l|l
  · exact .inl (edge p q r h l hi)
  exact .inr ⟨edge r q f (j:=1) (by rw [v]) lo.le l,fun z => lo.ne (congrArg R z)⟩

def margin (X A : Diagram) := top8 A <+: X ∨ (up A <+: X ∧ up A ≠ X)

theorem upper (q : Path D X) (e : R X = total) (lo : R U < total) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 35 ∧ i ≠ 18 ∧ X.take 7 = cut i ∧
        (i=35 → margin X U) ∧ (i=17 → margin X P) := by
  obtain ⟨Y,⟨s,r,_,i,⟨a,b,h,c,j⟩,_⟩,_⟩ := Graph.table lo
  have g := inside_of_rank s (lo.trans_eq r.symm) (r.trans_lt R5NewClock.ordinary_strict)
  have t := TR.same_rank g.path q (r.trans e.symm)
  obtain rfl := t
  have l := ((rank_index_iff g i a (by omega)).mp c).2
  refine ⟨i,a,b,h,c,?_,?_⟩
  · rintro rfl
    exact eight q (OrdinalBridge.reachable 34 (by decide)) TowerGraph.U_path
      (List.prefix_iff_eq_take.mpr (by cbv)) (by cbv) ((TowerGraph.windows.1.mp lo).trans_eq e.symm) l
  rintro rfl
  have v : R P < R (cut 17) :=
    (rank_lt_iff (OrdinalBridge.reachable 19 (by decide)) (OrdinalBridge.reachable 17 (by decide))).mpr (by decide)
  have k := TowerGraph.windows.2.1.mp (v.trans (j (.inl rfl)))
  exact eight q (OrdinalBridge.reachable 16 (by decide)) TowerGraph.P_path
    (List.prefix_iff_eq_take.mpr (by cbv)) (by cbv) (k.trans_eq e.symm) l

theorem unified (q : Path D X) (e : R X = total) :
    (∃ i : ℕ, i ≤ 11 ∧ R (low i) ≤ total ∧ total < R (ceiling i) ∧
      low i <+: X ∧ (i=11 → nested.take 8 <+: X)) ∨ X = U ∨
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ 35 ∧ i ≠ 18 ∧ X.take 7 = cut i ∧
        (i=35 → margin X U) ∧ (i=17 → margin X P)) := by
  rcases lt_trichotomy total (R U) with a|a|a
  · exact .inl (below q e a)
  · exact .inr (.inl (TR.same_rank q u_path (e.trans a)))
  exact .inr (.inr (upper q e a))

theorem low_length (i : ℕ) (h : i ≤ 11) : (low i).length = 7 := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cbv

theorem seven (q : Path D X) (e : R X = total) :
    (∃ i : ℕ, i ≤ 11 ∧ X.take 7 = low i ∧ (i=11 → nested.take 8 <+: X)) ∨ X = U ∨
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ 35 ∧ i ≠ 18 ∧ X.take 7 = cut i ∧
        (i=35 → margin X U) ∧ (i=17 → margin X P)) := by
  rcases unified q e with ⟨i,h,_,_,p,t⟩|r
  · exact .inl ⟨i,h,by rw [←low_length i h];exact (List.prefix_iff_eq_take.mp p).symm,t⟩
  exact .inr r

#print axioms seven
end R5Pos.Window
