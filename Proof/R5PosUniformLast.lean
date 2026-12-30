import R5PosUniformOmega
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
noncomputable section
namespace R5Pos.UniformGraph
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO
open OrdinalBridge.TbmsLower.Beyond (Brick Valid mass_reach op_le)
open scoped Ordinal
open R5Pos.Uniform
open R5Pos.EnumGraph (pair slide_pair Match Controlled)
open R5Pos.Graph (total)
open R5TRExtraComplete (globalWO)
variable {V X Y : Diagram} {m : List Diagram} {a θ β : Ordinal.{0}} {b : Brick}
open OrdinalBridge OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open ForkGraph (digits run_digits)

abbrev last (V : Diagram) := repeatTriple omegaBrick V

theorem last_eq (V : Diagram) : last V = limit V ++ triple (V.length+1) (V.length+5) ++
    [⟨1,[V.length+6,V.length+9],[]⟩] := by
  rw [last,repeatTriple,latch,omega_eq,tileTriple]
  simp [link,limit_eq,graph,brick,omegaBrick,triple,up,EnumGraph.pair,ClosureGraph.base,Nat.add_assoc]

theorem later_match : Match omegaBrick ((later 0).H 0) := by
  rw [later,Scale.start];exact match_omega

theorem last_rank (v : 0 < V.length) (p : Path D (last V)) : R (last V) = laterNext (R V) :=
  repeat_rank (f:=later) later_match (fun _ => rfl) v p

theorem last_gap (v : 0 < V.length) (p : Path D (last V)) : R V < total ↔ R (last V) < total := by
  rw [last_rank v p]
  exact ⟨later_strict globalWO,fun h => (Order.succ_le_iff.mp (le_nfpFamily _ _)).trans h⟩

theorem limit_lt (p : Path D (last V)) : R (limit V) < R (last V) := by
  rw [last_eq] at p ⊢
  apply proper_lt (sound030.ofPath p) ((List.prefix_append ..).trans (List.prefix_append ..))
  intro h
  have t := congrArg List.length h
  simp [triple] at t

/-- 最后一位展开前保留第二次三行复制的回接行。 -/
def lastWord := digits 3 ++ [3,2] ++ List.replicate 21 0 ++ [1,1,2]
def lastAddress (n : ℕ) := lastWord ++ [n+2]

theorem last_literal : fromLimit 0 lastWord = last nested := by
  have e (s : List ℕ) : fromLimit 0 (digits 3 ++ s) = run op (fromLimit 0 (digits 3)) s := by
    simp [fromLimit,run,List.foldl_append]
  rw [lastWord,List.append_assoc,List.append_assoc,e,run_digits,last_eq,limit_eq,old];cbv

theorem last_path : Path D (last nested) := by rw [←last_literal];exact R5TriLower.via _

theorem last_digits (n : ℕ) : fromLimit 0 (lastAddress n) = repeatGraph omegaBrick nested (n+2) := by
  rw [←repeat_series,←full_latch last_path,←show last nested =
    latch (nested ++ omegaBrick.part nested) (tileTriple omegaBrick nested) from rfl,←last_literal]
  simp [lastAddress,fromLimit,run,List.foldl_append]

theorem last_series : StrictMono (fun n => R (fromLimit 0 (lastAddress n))) ∧
    (⨆ n, R (fromLimit 0 (lastAddress n))) = R (fromLimit 0 lastWord) ∧
    R (fromLimit 0 lastWord) = laterNext (R nested) ∧
    ∀ n, R (fromLimit 0 (lastAddress n)) = (later (n+1)).jump (R nested) := by
  simp only [last_digits,last_literal]
  exact ⟨repeated_rising last_path,(repeated_sup last_path).symm,last_rank (by decide) last_path,
    fun n => repeated_rank (f:=later) later_match (fun _ => rfl) (by decide) (repeated last_path n)⟩

theorem last_bounds (n : ℕ) : R (fromLimit 0 word) < R (fromLimit 0 (lastAddress n)) ∧
    R (fromLimit 0 (lastAddress n)) < R (fromLimit 0 lastWord) ∧
    R (fromLimit 0 lastWord) < Graph.ρ (point 4) ∧ Graph.ρ (point 4) < total ∧
    R (fromLimit 0 lastWord) < R OrdinalBridge.U := by
  letI := globalWO
  obtain ⟨_,_,_,a,b,c,d,_⟩ := result
  have h : Graph.ρ R5KLowerGap.tip < Graph.ρ Graph.fourth := (typein_lt_typein _).mpr R5KLowerGap.star_lt
  have l : R nested < Graph.ρ (point 3) := a.trans (b.trans (c.trans (d.trans h)))
  rw [last_literal,literal,last_digits]
  refine ⟨?_,?_,(last_rank (by decide) last_path).trans_lt (later_bound globalWO 1 l.le),
    typein_lt_type _ _,(rank_lt_iff last_path Window.u_path).mpr (by decide +kernel)⟩
  · rw [←omega_eq,←repeat_series]
    have q := repeated last_path n
    rw [←repeat_series] at q
    have pref (U W : Diagram) (k : ℕ) : U <+: series U W k := by
      induction k with
      | zero => exact List.prefix_refl _
      | succ k ih => rw [series];exact ih.trans (List.prefix_append ..)
    apply proper_lt (sound030.ofPath q) (pref _ _ _)
    intro e
    have k := congrArg List.length e
    simp [series_len,tileTriple,triple,EnumGraph.pair] at k
  rw [←repeat_series,←full_latch last_path]
  exact step_lt (sound030.ofPath last_path) ⟨by decide,n+2,rfl⟩

#print axioms last_series
#print axioms last_bounds
end R5Pos.UniformGraph
