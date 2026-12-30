import R5PosUniformAddress
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
noncomputable section
namespace R5Pos.UniformGraph
open IBLP IBLP.WF030 IBLP.Shift
open OrdinalBridge.TbmsLower.Beyond (Brick Valid mass_reach op_le)
open scoped Ordinal
open R5Pos.Uniform
open R5Pos.EnumGraph (pair slide_pair Match Controlled)
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
variable {V X Y : Diagram} {m : List Diagram} {a θ β : Ordinal.{0}} {b : Brick}
open OrdinalBridge OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open ForkGraph (span)
open IterGraph (front)
variable {A : Diagram}

def extend (A : Diagram) := op (span A 3) 3

theorem frame (a : A = U ∨ A = P) : extend A = graph A 0 ++ [⟨3,[0,1,7,8,11],[]⟩] ∧
    op (extend A) 1 = limit A := by
  rw [limit_eq,old];rcases a with rfl|rfl <;> constructor <;> cbv

theorem branch (a : A = U ∨ A = P) : Path D (span A 3) := by
  have f : Path D (front A) := by
    rcases a with rfl|rfl
    · exact IterGraph.path_front (OrdinalBridge.reachable 33 (by decide)) IterGraph.U_frame 0
    exact IterGraph.path_front (OrdinalBridge.reachable 15 (by decide)) IterGraph.P_frame 0
  exact below_run (f.next 2 ((sound030.ofPath f).always _)) (List.replicate 3 1)

theorem attained (a : A = U ∨ A = P) : Path D (limit A) ∧ R (limit A) = Uniform.next (R A) ∧
    (R A < total ↔ R (limit A) < total) ∧ R (limit A) ≠ total ∧
    R (ClosureGraph.top ClosureGraph.base A) < R (limit A) := by
  have s := branch a
  have t : Path D (extend A) := s.next 3 ((sound030.ofPath s).always _)
  have p := t.next 1 ((sound030.ofPath t).always _)
  rw [(frame a).2] at p
  have v : 0 < A.length := by rcases a with rfl|rfl <;> decide
  refine ⟨p,limit_rank v p,gap v p,unequal v p,?_⟩
  rw [limit_eq,old] at p ⊢
  exact proper_lt (sound030.ofPath p) (List.prefix_append ..) (by simp)

def margin (X A : Diagram) := front A <+: X ∨ (∃ i ≤ 3, span A i <+: X) ∨
    (Uniform.next (R A) < R X ∧ (extend A <+: X ∨ (limit A <+: X ∧ 11 < X.length)))

open IterGraph (path_front Frame U_frame P_frame)
open OrdinalBridge.TbmsLower.Beyond (gamma_base)
open DiagGraph (fork)

theorem tighten {Y : Diagram} (a : A = U ∨ A = P) (p : Path D Y) (h : Frame A Y) (q : Path D X)
    (e : R X = total) (u : VerticalGraph.margin X A) : margin X A := by
  rcases u with b|b
  · exact .inl b
  right
  have pf : Path D (front A) := path_front p h 0
  have r : Path D (span A 4) := below_run (pf.next 2 ((sound030.ofPath pf).always _)) _
  have l : R A < total := by
    have v := q.trans (Path.ofPrefix b)
    have g := VerticalGraph.price v (by rcases a with rfl|rfl <;> decide)
    exact ((gamma_base _).trans_eq g.symm).trans_le ((Star.down q (Path.ofPrefix b)).trans_eq e)
  have low : R (span A 4) < R X := by
    rw [ClosureGraph.frame a] at r ⊢
    exact ((ClosureGraph.top_gap (by rcases a with rfl|rfl <;> decide) r).mp l).trans_eq e.symm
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
  obtain ⟨i,k,g,t⟩ := IterGraph.descend pf q (j:=2) (List.prefix_refl _) low.le hi
  by_cases h : i ≤ 3
  · exact .inl ⟨i,h,g⟩
  have lim : R (limit A) < R X := ((attained a).2.2.1.mp l).trans_eq e.symm
  refine .inr ⟨(attained a).2.1.symm.trans_lt lim,?_⟩
  have z : R X < R (span A 3) := by
    have u := t.resolve_left (by omega)
    rw [show i-1 = 3 by omega] at u
    exact u
  have sp := branch a
  have xp : Path D (extend A) := sp.next 3 ((sound030.ofPath sp).always _)
  rcases le_or_gt (R (extend A)) (R X) with d|d
  · exact .inl (Window.edge sp q xp (j:=3) (List.prefix_refl _) d z)
  have pref := Window.edge xp q (attained a).1 (j:=1) (by rw [(frame a).2]) lim.le d
  refine .inr ⟨pref,?_⟩
  have len : (limit A).length = 11 := by rw [limit_eq,old];rcases a with rfl|rfl <;> rfl
  exact lt_of_not_ge fun p => lim.ne (congrArg R (pref.eq_of_length_le (p.trans_eq len.symm)))

theorem seven (q : Path D X) (e : R X = total) :
    (∃ i : ℕ, i ≤ 11 ∧ X.take 7 = Window.low i ∧ (i=11 → nested.take 8 <+: X) ∧
      R (limit nested) < R X) ∨ X = U ∨
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ 34 ∧ i ≠ 17 ∧ i ≠ 18 ∧ X.take 7 = cut i ∧
        (i=34 → margin X U) ∧ (i=16 → margin X P)) := by
  rcases VerticalGraph.seven q e with ⟨i,h,t,f,_⟩|d|⟨i,h,l,t,u,r,w,z⟩
  · exact .inl ⟨i,h,t,f,(congrArg R literal).symm.trans_lt ((bounds 0).2.2.1.trans_eq e.symm)⟩
  · exact .inr (.inl d)
  refine .inr (.inr ⟨i,h,l,t,u,r,?_,?_⟩)
  · rintro rfl
    exact tighten (.inl rfl) (OrdinalBridge.reachable 33 (by decide)) U_frame q e (w rfl)
  rintro rfl
  exact tighten (.inr rfl) (OrdinalBridge.reachable 15 (by decide)) P_frame q e (z rfl)

#print axioms attained
#print axioms seven
end R5Pos.UniformGraph
