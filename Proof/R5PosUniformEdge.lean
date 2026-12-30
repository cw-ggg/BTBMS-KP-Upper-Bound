import R5PosUniformLast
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
open IterGraph (path1)

def edge (A : Diagram) := limit A ++ [⟨1,[8,11,12],[]⟩]

theorem edges (a : A = U ∨ A = P) : edge A <+: op (extend A) 2 ∧
    op (path1 (edge A) 2) 2 = last A := by
  rw [edge,last_eq,limit_eq,old];rcases a with rfl|rfl <;>
    exact ⟨List.prefix_iff_eq_take.mpr (by cbv),by cbv⟩

theorem route (a : A = U ∨ A = P) : Path D (extend A) ∧ Path D (path1 (edge A) 2) ∧ Path D (last A) := by
  have p := branch a
  have s : Path D (extend A) := p.next 3 ((sound030.ofPath p).always _)
  have f := (s.next 2 ((sound030.ofPath s).always _)).trans (Path.ofPrefix (edges a).1)
  have t : Path D (path1 (edge A) 2) := below_run f (List.replicate 2 1)
  refine ⟨s,t,?_⟩
  rw [←(edges a).2];exact t.next 2 ((sound030.ofPath t).always _)

theorem attained_last (a : A = U ∨ A = P) : Path D (last A) ∧ R (last A) = laterNext (R A) ∧
    (R A < total ↔ R (last A) < total) ∧ R (last A) ≠ total ∧ R (limit A) < R (last A) := by
  have p := (route a).2.2
  have v : 0 < A.length := by rcases a with rfl|rfl <;> decide
  refine ⟨p,last_rank v p,last_gap v p,?_,limit_lt p⟩
  intro e
  have l := (Order.succ_le_iff.mp (Ordinal.le_nfpFamily laterE (Order.succ (R A)))).trans_eq
    ((last_rank v p).symm.trans e)
  exact ((last_gap v p).mp l).ne e

theorem inside (a : A = U ∨ A = P) (q : Path D X) (e : R X = total) (low : R A < total)
    (hi : R X < R (extend A)) : (∃ i ≤ 2, path1 (edge A) i <+: X) ∨
      (last A <+: X ∧ 15 < X.length ∧ laterNext (R A) < R X) := by
  obtain ⟨p,t,_⟩ := route a
  rcases le_or_gt (R (path1 (edge A) 2)) (R X) with d|d
  · obtain ⟨i,u,b,_⟩ := IterGraph.descend p q (edges a).1 d hi
    exact .inl ⟨i,u,b⟩
  have h := ((attained_last a).2.2.1.mp low).trans_eq e.symm
  have pref := Window.edge t q (attained_last a).1 (j:=2) (by rw [(edges a).2]) h.le d
  have len : (last A).length = 15 := by rw [last_eq,limit_eq,old];rcases a with rfl|rfl <;> rfl
  exact .inr ⟨pref,lt_of_not_ge (fun z => h.ne (congrArg R (pref.eq_of_length_le (z.trans_eq len.symm)))),
    (attained_last a).2.1.symm.trans_lt h⟩

def border (X A : Diagram) := front A <+: X ∨ (∃ i ≤ 3, span A i <+: X) ∨ (extend A <+: X) ∨
    (∃ i ≤ 2, path1 (edge A) i <+: X) ∨ (last A <+: X ∧ 15 < X.length ∧ laterNext (R A) < R X)

theorem tighten_last (a : A = U ∨ A = P) (q : Path D X) (e : R X = total) (h : margin X A) : border X A := by
  rcases h with f|b|⟨l,d|⟨p,_⟩⟩
  · exact .inl f
  · exact .inr (.inl b)
  · exact .inr (.inr (.inl d))
  right;right;right
  apply inside a q e ((next_gt _).trans (l.trans_eq e))
  apply (rank_lt_iff q (route a).1).mpr
  obtain ⟨Z,rfl⟩ := p
  rw [limit_eq,(frame a).1,keys,keys,List.append_assoc,List.map_append,List.map_append,List.map_append]
  generalize (graph A 0).map Line.key = s
  induction s with
  | nil => apply List.cons_lt_cons_iff.mpr;left;rcases a with rfl|rfl <;> decide
  | cons t s ih => exact List.cons_lt_cons_iff.mpr (.inr ⟨rfl,ih⟩)

theorem classification (q : Path D X) (e : R X = total) :
    (∃ i : ℕ, i ≤ 11 ∧ X.take 7 = Window.low i ∧ (i=11 → nested.take 8 <+: X) ∧
      R (last nested) < R X) ∨ X = U ∨
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ 34 ∧ i ≠ 17 ∧ i ≠ 18 ∧ X.take 7 = cut i ∧
        (i=34 → border X U) ∧ (i=16 → border X P)) := by
  rcases seven q e with ⟨i,h,t,f,_⟩|d|⟨i,h,l,t,u,r,w,z⟩
  · have lb := (last_bounds 0).2.2.1.trans (last_bounds 0).2.2.2.1
    exact .inl ⟨i,h,t,f,(congrArg R last_literal).symm.trans_lt (lb.trans_eq e.symm)⟩
  · exact .inr (.inl d)
  exact .inr (.inr ⟨i,h,l,t,u,r,fun j => tighten_last (.inl rfl) q e (w j),
    fun j => tighten_last (.inr rfl) q e (z j)⟩)

#print axioms attained_last
#print axioms classification
end R5Pos.UniformGraph
