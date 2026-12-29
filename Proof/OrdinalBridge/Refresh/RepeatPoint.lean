import OrdinalBridge.Refresh.Margin

/-! Arbitrarily many changes of the retained base fit below a common
binary diagonal. A literal iBLP two-point limit realizes the repetitions. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Relift
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal Next
open scoped Ordinal
noncomputable section
variable {V T : Diagram} {a β : Ordinal.{0}}

/-- Each use of `grow` may choose an entirely different continuation,
including a new limit. Each use of `cut` allows any smaller diagram. -/
inductive Chain (a : Ordinal.{0}) : Diagram → Prop
  | seed {V : Diagram} : R V ≤ a → Chain a V
  | grow {V T : Diagram} : Chain a V → Covered (R V) T → Chain a T
  | cut {V T : Diagram} : Chain a V → R T ≤ R V → Chain a T

def Fan (a : Ordinal.{0}) (T : Diagram) :=
  Chain a T ∨ (Path D T ∧ 0 < (active T).pivot ∧ ∀ n, Chain a (op T (n+2)))

theorem Chain.bound (s : Chain a V) (l : a < β) (c : LocalStatic.Closed β) : R V < β := by
  induction s with
  | seed p => exact p.trans_lt l
  | cut _ p ih => exact p.trans_lt ih
  | grow _ p ih =>
    obtain ⟨b,h,u⟩ := cover_bound c.1 c.2 ih
    exact (u p).trans_lt h

theorem many_fan {δ : Ordinal.{0}} (m : LocalStatic.Many δ) (l : a < δ) :
    ∃ β < δ, ∀ {T}, Fan a T → R T ≤ β := by
  obtain ⟨β,h,u,c⟩ := m _ l
  refine ⟨β,u,?_⟩
  rintro T (s|⟨p,t,d⟩)
  · exact (s.bound h c).le
  rw [expand_lim (sound030.ofPath p) t]
  exact Ordinal.iSup_le_iff.mpr fun i => ((d i).bound h c).le

theorem fan_bound {k : ℕ} (l : a < FairSeed.two (k+1)) :
    ∃ β < FairSeed.two (k+1), ∀ {T}, Fan a T → R T ≤ β :=
  many_fan (fun _ => LocalStatic.cofinal) l

def packet (u : ℕ) : Diagram := resetRows u ++
  [⟨2,[0,1,u+1,u+5],[]⟩,⟨3,[0,1,u+1,u+5,u+6],[]⟩] ++
  Marked.tri (u+5) ++ [Marked.tag (u+5)]

theorem packet_eq (V : Diagram) : liftPoint V = V ++ packet V.length := by
  simp only [liftPoint,Marked.start,stem,locked,packet,List.append_assoc]

abbrev runBlocks (V : Diagram) := series V (packet V.length)
abbrev repeatPoint (V : Diagram) := latch V (packet V.length)

theorem advance (v : 0 < V.length) (i : ℕ) :
    runBlocks V (i+1) = liftPoint (runBlocks V i) := by
  rw [packet_eq,runBlocks,series,tile,series_len]
  apply congrArg (_ ++ ·)
  let f := TR.slide (V.length+1) (packet V.length).length i
  have p : f 0 = 0 := if_pos (by omega)
  have r : f 1 = 1 := if_pos (by omega)
  have t (a : ℕ) (h : 0 < a) : f (V.length+a)=V.length+i*(packet V.length).length+a := by
    unfold f;rw [TR.slide,if_neg (by omega)];omega
  change (packet V.length).map (pushLine f) = _
  simp only [packet,resetRows,cap,closing,Marked.tri,Marked.low,Marked.arc,Marked.high,Marked.tag,
    List.map_append,List.map_cons,List.map_nil,pushLine,p,r,t 1 (by decide),t 2 (by decide),
    t 3 (by decide),t 4 (by decide),t 5 (by decide),t 6 (by decide),t 7 (by decide),
    t 8 (by decide),t 9 (by decide),t 10 (by decide)]

theorem run_chain (v : 0 < V.length) (n : ℕ) (p : Path D (runBlocks V n)) :
    Chain (R V) (runBlocks V n) := by
  induction n with
  | zero => exact .seed le_rfl
  | succ n ih =>
    have prev : Path D (runBlocks V n) := p.trans (Path.append _ _)
    rw [advance v] at p ⊢
    have t : 0 < (runBlocks V n).length := by rw [runBlocks,series_len];omega
    exact (ih prev).grow ((stem_continue _).cover t (stem_len _) p)

theorem repeat_fan (v : 0 < V.length) (p : Path D (repeatPoint V)) : Fan (R V) (repeatPoint V) := by
  refine .inr ⟨p,latch_pos ..,fun n => ?_⟩
  have q := p.next (n+2) ((sound030.ofPath p).always _)
  rw [full_latch p] at q ⊢
  exact run_chain v _ q

theorem repeat_lt (v : 0 < V.length) (p : Path D (repeatPoint V)) (l : R V < FairSeed.two 1) :
    R (repeatPoint V) < FairSeed.two 1 := by
  obtain ⟨_,u,b⟩ := fan_bound l
  exact (b (repeat_fan v p)).trans_lt u

theorem repeated_strict (p : Path D (repeatPoint V)) (n : ℕ) :
    R (op (repeatPoint V) (n+2)) < R (op (repeatPoint V) (n+3)) := by
  have q := (sound030.ofPath p).next (n+3)
  rw [full_latch p (n+1)] at q ⊢
  rw [full_latch p n]
  apply proper_lt q (List.prefix_append ..)
  intro e
  have h := congrArg List.length e
  rw [series_len,series_len,show (packet V.length).length = 10 by rfl] at h
  omega

def repeatSuffix := [2,0,3,0,0,1,1,1,2,2,0] ++ List.replicate 9 1
def finalPoint := run op (ones 11) repeatSuffix

theorem final_path : Path D finalPoint := below_run (below_run (.here _) (List.replicate 11 1)) _

set_option maxRecDepth 24576
set_option maxHeartbeats 8000000

theorem final_eq : finalPoint = repeatPoint B := by cbv

theorem literal_final : fromLimit 0 ([3,0] ++ List.replicate 11 1 ++ repeatSuffix) = finalPoint := rfl

theorem strict_target : R target < R (op finalPoint 2) := by
  have p := final_path
  rw [final_eq] at p ⊢
  have s := (sound030.ofPath p).next 2
  rw [full_latch p 0] at s ⊢
  rw [target_eq,packet_eq,← series_one]
  apply proper_lt s (List.prefix_append ..)
  intro e
  have h := congrArg List.length e
  rw [series_len,series_len] at h
  exact (by decide : B.length + 1 * (packet B.length).length ≠ B.length + (0+2) * (packet B.length).length) h

theorem final_window : R code02 < R target ∧ R target < R (op finalPoint 2) ∧
    R (op finalPoint 2) < R finalPoint ∧ R finalPoint < FairSeed.two 1 ∧
    FairSeed.two 1 < OmegaY.PTO.Fair.gamma 2 0 ∧ OmegaY.PTO.Fair.gamma 2 0 < OmegaY.PTO.b 3 := by
  have p := final_path
  obtain ⟨l,h,_,m,n⟩ := lower_window
  refine ⟨l.trans h,strict_target,step_lt (sound030.ofPath p) ⟨by rw [final_eq];decide,2,rfl⟩,?_,m,n⟩
  rw [final_eq] at p ⊢
  exact repeat_lt (by decide) p FairSeed.small_window.2.2.2.2

#print axioms packet_eq
#print axioms final_path
#print axioms Chain.bound
#print axioms many_fan
#print axioms fan_bound
#print axioms advance
#print axioms run_chain
#print axioms repeat_fan
#print axioms repeat_lt
#print axioms repeated_strict
#print axioms final_eq
#print axioms literal_final
#print axioms strict_target
#print axioms final_window
end
end OrdinalBridge.TbmsLower.Higher.Multi.Relift
