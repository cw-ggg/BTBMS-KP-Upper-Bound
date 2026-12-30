import R5PosEnumGap
set_option autoImplicit false
set_option maxRecDepth 34000
set_option maxHeartbeats 25000000
noncomputable section
namespace R5Pos.EnumGraph
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
open scoped Ordinal
open R5Pos.DiagGraph (fork literal)
open R5Pos.IterGraph (route)
open OrdinalBridge.TbmsLower.Beyond (gamma gamma_base)
variable {X A : Diagram}
open IterGraph (path1 front path_front Frame U_frame P_frame)

open ForkGraph (span)

def line (A : Diagram) (j : ℕ) := path1 (limit A ++ [⟨1,[8,10,11],[]⟩]) j

theorem frame (a : A = U ∨ A = P) : span A 5 = limit A ∧
    line A 0 <+: op (span A 4) 2 ∧ op (line A 2) 2 = repeatPair omegaBrick A ∧
    line A 1 = limit A ++ [⟨1,[10,11],[]⟩] ∧ line A 2 = limit A ++ [⟨1,[8,11],[]⟩] := by
  refine ⟨?_,List.prefix_iff_eq_take.mpr ?_,?_,?_,?_⟩ <;> rcases a with rfl|rfl <;> cbv

def margin (X A : Diagram) := front A <+: X ∨
    (∃ i ≤ 4, span A i <+: X) ∨ (∃ i ≤ 2, line A i <+: X) ∨
    (repeatPair omegaBrick A <+: X ∧ R (repeatPair omegaBrick A) < R X ∧ 13 < X.length)

theorem tighten {Y : Diagram} (a : A = U ∨ A = P) (p : Path D Y) (h : Frame A Y) (q : Path D X)
    (e : R X = total) (u : VerticalGraph.margin X A) : margin X A := by
  rcases u with b|b
  · exact .inl b
  right
  have pf : Path D (front A) := path_front p h 0
  have r : Path D (span A 5) := below_run (pf.next 2 ((sound030.ofPath pf).always _)) _
  have l : R A < total := by
    have v := q.trans (Path.ofPrefix b)
    have g := VerticalGraph.price v (by rcases a with rfl|rfl <;> decide)
    exact ((gamma_base _).trans_eq g.symm).trans_le ((Star.down q (Path.ofPrefix b)).trans_eq e)
  have low : R (span A 5) < R X := by
    rw [(frame a).1] at r ⊢
    exact ((gap (by rcases a with rfl|rfl <;> decide) r).mp l).trans_eq e.symm
  have hi : R X < R (front A) := by
    apply (rank_lt_iff q pf).mpr
    obtain ⟨Z,rfl⟩ := b
    rw [IterGraph.front,fork,keys,keys,List.append_assoc,List.map_append,List.map_append,List.map_append]
    generalize (closedTop A).map Line.key = s
    induction s with
    | nil =>
      apply List.cons_lt_cons_iff.mpr;left
      rcases a with rfl|rfl <;> decide
    | cons t s ih => exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,ih⟩)
  obtain ⟨i,k,g,u⟩ := IterGraph.descend pf q (j:=2) (List.prefix_refl _) low.le hi
  by_cases t : i ≤ 4
  · exact .inl ⟨i,t,g⟩
  have eq : i = 5 := by omega
  subst i
  have hi4 : R X < R (span A 4) := u.resolve_left (by decide)
  have y : Path D (span A 4) := below_run (pf.next 2 ((sound030.ofPath pf).always _)) _
  have t0 := (frame a).2.1
  have s : Path D (line A 0) := (y.next 2 ((sound030.ofPath y).always _)).trans (Path.ofPrefix t0)
  have v : Path D (line A 2) := below_run s (List.replicate 2 1)
  have w := v.next 2 ((sound030.ofPath v).always _)
  rw [(frame a).2.2.1] at w
  have lo := ((last_gap (by rcases a with rfl|rfl <;> decide) w).mp l).trans_eq e.symm
  have e0 : path1 (line A 0) 2 = line A 2 := rfl
  rcases le_or_gt (R (line A 2)) (R X) with t|t
  · obtain ⟨j,d,f,_⟩ := IterGraph.descend y q t0 ((congrArg R e0).trans_le t) hi4
    exact .inr (.inl ⟨j,d,f⟩)
  have pre : repeatPair omegaBrick A <+: X := Window.edge v q w (j:=2)
    (by rw [(frame a).2.2.1]) lo.le t
  refine .inr (.inr ⟨pre,lo,?_⟩)
  have l13 : (repeatPair omegaBrick A).length = 13 := by rcases a with rfl|rfl <;> decide
  exact lt_of_not_ge fun r => lo.ne (congrArg R (pre.eq_of_length_le (r.trans_eq l13.symm)))

theorem seven (q : Path D X) (e : R X = total) :
    (∃ i : ℕ, i ≤ 11 ∧ X.take 7 = Window.low i ∧ (i=11 → nested.take 8 <+: X) ∧
      R (repeatPair omegaBrick nested) < R X) ∨ X = U ∨
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ 34 ∧ i ≠ 17 ∧ i ≠ 18 ∧ X.take 7 = cut i ∧
        (i=34 → margin X U) ∧ (i=16 → margin X P)) := by
  rcases VerticalGraph.seven q e with ⟨i,h,t,f,_⟩|d|⟨i,h,l,t,u,r,w,z⟩
  · exact .inl ⟨i,h,t,f,(congrArg R last_eq).symm.trans_lt ((last_bounds 0).2.2.1.trans_eq e.symm)⟩
  · exact .inr (.inl d)
  refine .inr (.inr ⟨i,h,l,t,u,r,?_,?_⟩)
  · rintro rfl
    exact tighten (.inl rfl) (OrdinalBridge.reachable 33 (by decide)) U_frame q e (w rfl)
  rintro rfl
  exact tighten (.inr rfl) (OrdinalBridge.reachable 15 (by decide)) P_frame q e (z rfl)

#print axioms seven
end R5Pos.EnumGraph
