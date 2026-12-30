import R5PosDeepLimit
import R5PosWindow
/-! 原版 iBLP 中的两行下界和七行分格限制。 -/
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 25000000
noncomputable section
namespace R5Pos.DeepGraph
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open OneY.PairPTO (epsilonAbove)
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.Graph (total ρ fourth)
open R5TRExtraComplete (globalWO)
open OmegaY.PTO.Gap.Original (nextLimit)
open scoped Ordinal
variable {X A Y : Diagram}

def start := R5TriLower.stem ++ (suffix.dropLast ++ [2,0,0,0,0] ++ List.replicate 6 1)

theorem addresses : fromLimit 0 (start ++ [1]) = after nested ∧
    fromLimit 0 (start ++ [2] ++ List.replicate 11 0 ++ [1]) = peak nested := by
  constructor <;> cbv

theorem after_path : Path D (after nested) := by
  rw [←addresses.1];exact R5TriLower.via _

theorem peak_path : Path D (peak nested) := by
  rw [←addresses.2];exact R5TriLower.via _

theorem gap (p : Path D (peak X)) (ne : X ≠ []) : R X < total ↔ R (peak X) < total := by
  rw [peak_type p (List.length_pos_iff.mpr ne)]
  exact ⟨Deep.next_limit globalWO,fun h => (Ordinal.le_iSup (fun i : ℕ => epsilonAbove^[i] (R X)) 0).trans_lt h⟩

theorem bounds : R (TowerGraph.up nested) < R (after nested) ∧
    R (after nested) = epsilonAbove (R nested) ∧ R (after nested) < R (peak nested) ∧
    R (peak nested) = nextLimit (R nested) ∧ R (peak nested) < total ∧ R (peak nested) < R U := by
  have a := Graph.bounds
  have lo : R nested < total := a.1.trans (a.2.2.2.1.trans_lt a.2.2.2.2.2.1)
  exact ⟨(rank_lt_iff TowerGraph.reached after_path).mpr (by decide +kernel),
    after_eq (by decide) after_path,(rank_lt_iff after_path peak_path).mpr (by decide +kernel),
    peak_type peak_path (by decide),(gap peak_path (by decide)).mp lo,
    (rank_lt_iff peak_path Window.u_path).mpr (by decide +kernel)⟩

theorem peakU : Path D (peak U) := by
  rw [show peak U = run op (cut 33) toPeak by cbv]
  exact below_run (OrdinalBridge.reachable 33 (by decide)) _

theorem peakP : Path D (peak P) := by
  rw [show peak P = run op (cut 15) toPeak by cbv]
  exact below_run (OrdinalBridge.reachable 15 (by decide)) _

theorem gaps : (R U < total ↔ R (peak U) < total) ∧ (R P < total ↔ R (peak P) < total) ∧
    R (cut 34) < R (peak U) ∧ R (peak U) < R (cut 33) ∧
    R (cut 16) < R (peak P) ∧ R (peak P) < R (cut 15) := by
  exact ⟨gap peakU (by decide),gap peakP (by decide),
    (rank_lt_iff (OrdinalBridge.reachable 34 (by decide)) peakU).mpr (by decide),
    (rank_lt_iff peakU (OrdinalBridge.reachable 33 (by decide))).mpr (by decide),
    (rank_lt_iff (OrdinalBridge.reachable 16 (by decide)) peakP).mpr (by decide),
    (rank_lt_iff peakP (OrdinalBridge.reachable 15 (by decide))).mpr (by decide)⟩

def margin (X A : Diagram) := closedTop A <+: X ∨ (peak A <+: X ∧ peak A ≠ X)

theorem eight (p : Path D X) (q : Path D Y) (r : Path D (peak A))
    (u : closedTop A <+: op Y 2) (e : op (closedTop A) 1 = peak A)
    (lo : R (peak A) < R X) (hi : R X < R Y) : margin X A := by
  have t := (q.next 2 ((sound030.ofPath q).always _)).trans (Path.ofPrefix u)
  rcases le_or_gt (R (closedTop A)) (R X) with l|l
  · exact .inl (Window.edge q p t u l hi)
  exact .inr ⟨Window.edge t p r (j:=1) (by rw [e]) lo.le l,fun h => lo.ne (congrArg R h)⟩

theorem upper (q : Path D X) (e : R X = total) (lo : R U < total) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 34 ∧ i ≠ 17 ∧ i ≠ 18 ∧ X.take 7 = cut i ∧
        (i=34 → margin X U) ∧ (i=16 → margin X P) := by
  have v := R5NewClock.ordinary_strict
  obtain ⟨Y,⟨s,r,_,i,⟨a,b,h,c,j⟩,_⟩,_⟩ := Graph.table lo
  have g := inside_of_rank s (lo.trans_eq r.symm) (r.trans_lt v)
  have t := TR.same_rank g.path q (r.trans e.symm)
  obtain rfl := t
  obtain ⟨l,u⟩ := (rank_index_iff g i a (by omega)).mp c
  have y := (gaps.1.mp lo).trans_eq e.symm
  have k : i ≠ 35 := by
    rintro rfl;exact u.not_ge (gaps.2.2.1.trans y).le
  have o : R P < R (cut 17) :=
    (rank_lt_iff (OrdinalBridge.reachable 19 (by decide)) (OrdinalBridge.reachable 17 (by decide))).mpr (by decide)
  have z : i ≠ 17 := by
    rintro rfl
    have f := gaps.2.1.mp (o.trans (j (.inl rfl)))
    exact u.not_ge ((gaps.2.2.2.2.1.trans f).trans_eq e.symm).le
  refine ⟨i,a,by omega,z,h,c,?_,?_⟩
  · rintro rfl
    exact eight q (OrdinalBridge.reachable 33 (by decide)) peakU
      (List.prefix_iff_eq_take.mpr (by cbv)) (by cbv) y u
  rintro rfl
  have t : R (cut 17) < R (cut 16) :=
    (rank_lt_iff (OrdinalBridge.reachable 17 (by decide)) (OrdinalBridge.reachable 16 (by decide))).mpr (by decide)
  have f := gaps.2.1.mp ((o.trans t).trans_le (l.trans_eq e))
  exact eight q (OrdinalBridge.reachable 15 (by decide)) peakP
    (List.prefix_iff_eq_take.mpr (by cbv)) (by cbv) (f.trans_eq e.symm) u

theorem seven (q : Path D X) (e : R X = total) :
    (∃ i : ℕ, i ≤ 11 ∧ X.take 7 = Window.low i ∧ (i=11 → nested.take 8 <+: X)) ∨ X = U ∨
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ 34 ∧ i ≠ 17 ∧ i ≠ 18 ∧ X.take 7 = cut i ∧
        (i=34 → margin X U) ∧ (i=16 → margin X P)) := by
  rcases lt_trichotomy total (R U) with a|a|a
  · obtain ⟨i,h,_,_,p,v⟩ := Window.below q e a
    exact .inl ⟨i,h,by rw [←Window.low_length i h];exact (List.prefix_iff_eq_take.mp p).symm,v⟩
  · exact .inr (.inl (TR.same_rank q Window.u_path (e.trans a)))
  exact .inr (.inr (upper q e a))

/-- 终图及稳定地址正下标的出发图都不可能以这两种扩展结尾。 -/
theorem barrier (p : Path D X) (lo : R X.dropLast < total) (hi : total ≤ R X)
    (a : A ≠ []) : X ≠ after A ∧ X ≠ peak A := by
  constructor
  · rintro rfl
    rw [after,List.dropLast_concat] at lo
    rw [after_eq a p] at hi
    exact hi.not_gt (Deep.next globalWO lo)
  rintro rfl
  rw [peak,List.dropLast_concat] at lo
  have q := p.trans (Path.append (after A) _)
  rw [after_eq a q] at lo
  exact hi.not_gt ((gap p a).mp ((OneY.PairPTO.epsilonAbove_lt _).trans lo))

theorem terminal (p : Path D X) (e : R X = total) (a : A ≠ []) : X ≠ after A ∧ X ≠ peak A := by
  have ne : X ≠ [] := by
    intro h;rw [h,rank_empty] at e
    exact ((rank_pos (sound030.ofPath peak_path) (by decide)).trans bounds.2.2.2.2.1).ne e
  exact barrier p ((step_lt (sound030.ofPath p) ⟨ne,0,rfl⟩).trans_eq e) e.ge a

theorem turn {n : ℕ} (p : Path D X) (hi : total ≤ R X) (t : R5TriDepth.turn X n)
    (pos : 0 < n) (a : A ≠ []) : X ≠ after A ∧ X ≠ peak A := by
  have h : R (op X 0) < total := (R5TriDepth.early_iff ((sound030.ofPath p).next _)).mp (t.2 0 pos)
  rw [IBLP.zero] at h
  exact barrier p h hi a

#print axioms bounds
#print axioms seven
#print axioms turn
end R5Pos.DeepGraph
