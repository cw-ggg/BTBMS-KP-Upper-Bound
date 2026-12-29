import R5TriLowerSocket

/-! 原版 0302 子图上的嵌入次数对角。普通名字的共同截点在取上确界前已固定。 -/
set_option autoImplicit false
noncomputable section
namespace R5TriLower
open IBLP IBLP.WF030 IBLP.Shift Ordinal OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi R5KBandsIterate
open R5KPriceRanks.Moving (C val)
open R5KLowerRestart.FairRun (graph)
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def fold (n : ℕ) := wrap^[n] block
def stage (n : ℕ) := J ++ (fold n).body J.length
def row : Diagram := [⟨2,[0,1,7,25],[]⟩]
def limitGraph := TR.latch T row

def suffix := [0,1,2,0,0,0] ++ List.replicate 10 1 ++ branch ++ [2] ++ List.replicate 9 1 ++ [2,0,0,0,0,1]

theorem word : fromLimit 0 ([3,0,2] ++ suffix) = limitGraph := by
  let u := [3,0,2,0,1,2,0,0,0] ++ List.replicate 10 1 ++ branch ++ [2]
  have cut : fromLimit 0 u = T ++ lead 7 22 24 := by cbv
  have eq : [3,0,2] ++ suffix = u ++ (List.replicate 9 1 ++ [2,0,0,0,0,1]) := rfl
  rw [eq];unfold fromLimit run at cut ⊢
  rw [List.foldl_append,cut];cbv

theorem by_Q : run op (op IBLP.D 2) suffix = limitGraph := word

theorem limit_path : Path IBLP.D limitGraph := by
  rw [←by_Q];exact below_run (Path.single _ _ (sound030.always _)) _

theorem charging (i : ℕ) : Works (2+3*i) (fold i) := by
  induction i with
  | zero => exact block_works
  | succ i ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,fold,Function.iterate_succ_apply']
    exact works_wrap ih

theorem zero_stage : stage 0 = T := rfl

theorem next_stage (i : ℕ) : stage (i+1) = stage i ++ [⟨2,[0,1,7,(stage i).length+1],[]⟩] := by
  change stage (i+1) = (J ++ (fold i).body J.length) ++ _
  rw [stage,fold,Function.iterate_succ_apply']
  exact unpack (fold i) J

theorem tiles (i : ℕ) : TR.series T row i = stage i := by
  induction i with
  | zero => exact zero_stage.symm
  | succ i ih =>
    have len := TR.series_len T row i
    rw [ih,show T.length = 24 from rfl,show row.length = 1 from rfl,Nat.mul_one] at len
    rw [TR.series,ih,next_stage,len,TR.tile,show T.length = 24 from rfl]
    simp [row,pushLine,TR.slide,show 25+i = 24+i+1 by omega]

theorem actual (i : ℕ) : op limitGraph (i+2) = stage (i+2) :=
  (TR.full_latch limit_path i).trans (tiles _)

theorem stage_path (i : ℕ) : Path IBLP.D (stage i) := by
  match i with
  | 0 => exact path
  | 1 =>
    have p := limit_path
    rw [limitGraph,TR.latch] at p
    exact p.trans (Path.append ..)
  | i+2 => rw [←actual];exact limit_path.next _ ((sound030.ofPath limit_path).always _)

theorem stage_lt (i : ℕ) : R (stage i) < endpoint ord (5+2*(2+3*i)) := by
  letI := ord
  obtain ⟨v,⟨p,m,e⟩,t⟩ := R5KGraphCeiling.atFloor ord (5+2*(2+3*i))
  have sm : v < graph.a := (typein_lt_typein _).mp
    (t.trans_lt ((R5KGraphCeiling.below ord _).trans_le (R5KGraphCeiling.upper ord)))
  let a : C := ⟨p,m.trans sm⟩
  let b : C := ⟨v,sm⟩
  have l : R J < pos ord a := YNext.Omega.J_upper.trans_lt
    (higher ord (p:=a) (E:=b) (R5KFairCompile.lower e (by omega)))
  have bound := charging i (anchor (p:=a) (E:=b) e) (V:=J) (by decide) l (stage_path i)
  exact bound.trans ((R5KGraphCeiling.subrank ord a).trans_lt (((typein_lt_typein _).mpr m).trans_eq t))

theorem stage_inc : StrictMono (fun i => R (stage i)) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have p := sound030.ofPath (stage_path (i+1))
  rw [next_stage] at p ⊢
  exact proper_lt p (List.prefix_append ..) (by simp)

theorem cofinal : R limitGraph = ⨆ i, R (stage (i+2)) := by
  rw [limitGraph,TR.limit_latch limit_path];simp_rw [tiles]

theorem each (i : ℕ) : R (stage i) < R limitGraph := by
  rw [cofinal]
  exact (stage_inc (show i < i+2 by omega)).trans_le (Ordinal.le_iSup _ i)

theorem final :
    letI := R5TRExtraComplete.globalWO
    R J < diagonalRank (R J) ∧ diagonalRank (R J) < R Z ∧ R Z < R T ∧
    R T < R limitGraph ∧ R limitGraph < R U ∧ R limitGraph ≤ Θ ∧ Θ < A ∧
    A < typein BTBMS.Std.lt R5KLowerGap.tip ∧ typein BTBMS.Std.lt R5KLowerGap.tip < type BTBMS.Std.lt := by
  have u : Path IBLP.D U := words.2.1 ▸ below_run (.here IBLP.D) [1,1]
  exact ⟨old.1,old.2.1,result.2.2.1,each 0,(rank_lt_iff limit_path u).mpr (by decide +kernel),
    cofinal.trans_le (Ordinal.iSup_le fun _ => ((stage_lt _).trans (R5KGraphCeiling.below ord _)).le),
    R5KGraphCeiling.strict ord,position.2.2.2.2⟩

#print axioms by_Q
#print axioms actual
#print axioms stage_inc
#print axioms cofinal
#print axioms final
end R5TriLower
