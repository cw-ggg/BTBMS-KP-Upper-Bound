import OrdinalBridge.OmegaExit.Triple

/-! 可直接从 fromLimit 复验的最后两个坐标、两条严格基本列。 -/
set_option autoImplicit false
namespace OmegaExit
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi Relift
open OmegaY.PTO (b omegaType)
noncomputable section
set_option maxRecDepth 24576
set_option maxHeartbeats 12000000

def suffix7 := [2,0,3,0,0,1,1,1,2,2,0] ++ List.replicate 7 1
def H := run op (ones 11) (suffix7 ++ [2,0,0,0,0])
def G := op H 1

theorem H_path : Path D H := below_run (below_run (.here _) (List.replicate 11 1)) _
theorem G_path : Path D G := H_path.next _ ((sound030.ofPath H_path).always _)

theorem H_eq : H = top stars B := by cbv
theorem G_eq : G = latch target (row 6 target.length) := by
  rw [G,H_eq,target_eq,packet_eq];cbv

theorem triple : R H < OmegaY.PTO.Fair.gamma 2 1 := by
  have p := H_path
  rw [H_eq] at p ⊢
  have l := (FairSeed.small_window.2.2.2.2.trans (FairSeed.two_bounds 1).2.1).trans
    ((typein_lt_type _ _).trans (OmegaY.PTO.Fair.gamma_gap 2 0))
  exact top_gamma fit_stars (by decide) l p

theorem G_op (n : ℕ) : op G (n+2) = series target (row 6 target.length) (n+2) := by
  have p := G_path
  rw [G_eq] at p ⊢
  exact full_latch p n

theorem H_op (n : ℕ) : op H (n+2) = repeatFrom point 16 (n+2) := by
  have p := H_path
  let A := row 6 target.length
  have e : H = target ++ A ++ lead 6 (target.length+1) (target ++ A).length := by
    rw [H_eq];unfold A;rw [target_eq,packet_eq];rfl
  rw [e] at p ⊢
  have r := (sound030.ofPath (p.trans (Path.append _ _))).rows
  rw [Forest.head_op (.triple _ _ _ (Nat.succ_pos _)) (by simp [A,row]) r p]
  change repeatFrom (target ++ row 6 target.length) (target.length+1) (n+2) = _
  rw [point_eq,target_eq,packet_eq]
  rfl

theorem start : R point < R (op G 2) := by
  have p := (sound030.ofPath G_path).next 2
  rw [G_op 0,target_eq,packet_eq] at p ⊢
  rw [point_eq]
  exact proper_lt p ⟨tile _ _ 1,by rw [series,series_one];rfl⟩ (by decide)

theorem rep_prefix (T : Diagram) (h n : ℕ) : repeatFrom T h n <+: repeatFrom T h (n+1) := by
  induction n with
  | zero => exact List.nil_prefix
  | succ n ih =>
    rw [repeatFrom,repeatFrom.eq_2 _ _ (n+1)]
    obtain ⟨L,e⟩ := ih.map (pushLine (fun v => if v=0 then h else T.length+v))
    exact ⟨L,by rw [List.append_assoc];exact congrArg (T ++ ·) e⟩

theorem strict (n : ℕ) : R (op G (n+2)) < R (op G (n+3)) ∧ R (op H (n+2)) < R (op H (n+3)) := by
  constructor
  · have p := (sound030.ofPath G_path).next (n+3)
    rw [G_op (n+1)] at p ⊢
    rw [G_op n]
    apply proper_lt p (List.prefix_append ..)
    intro e
    have l := congrArg List.length e
    rw [series_len,series_len,show (row 6 target.length).length = 1 from rfl] at l
    omega
  have p := (sound030.ofPath H_path).next (n+3)
  rw [H_op (n+1)] at p ⊢
  rw [H_op n]
  apply proper_lt p (rep_prefix point 16 (n+2))
  intro e
  have l := congrArg List.length e
  rw [rep_len,rep_len,show point.length=16 by rw [point_eq];rfl] at l
  omega

theorem limits : R G = ⨆ n : ℕ, R (op G (n+2)) ∧ R H = ⨆ n : ℕ, R (op H (n+2)) := by
  exact ⟨expand_lim (sound030.ofPath G_path) (by rw [G_eq];exact latch_pos ..),
    expand_lim (sound030.ofPath H_path) (by rw [H_eq];decide)⟩

theorem window : R finalPoint < R point ∧ R point < R (op G 2) ∧ R (op G 2) < R G ∧
    R G < R H ∧ R H < OmegaY.PTO.Fair.gamma 2 1 ∧ OmegaY.PTO.Fair.gamma 2 1 < b 3 ∧ b 3 < omegaType := by
  exact ⟨OmegaExit.address.1,start,step_lt (sound030.ofPath G_path) ⟨by rw [G_eq,target_eq];decide,2,rfl⟩,
    step_lt (sound030.ofPath H_path) ⟨by rw [H_eq];decide,1,rfl⟩,triple,OmegaExit.address.2.2⟩

def atSuffix (l : List ℕ) := fromLimit 0 ([3,0] ++ List.replicate 11 1 ++ l)

theorem addresses :
    R (atSuffix (suffix7 ++ [1,1])) < R (atSuffix (suffix7 ++ [1])) ∧
    R (atSuffix (suffix7 ++ [1])) < R (atSuffix (suffix7 ++ [2,0,0,0,0,1,2])) ∧
    R (atSuffix (suffix7 ++ [2,0,0,0,0,1,2])) < R (atSuffix (suffix7 ++ [2,0,0,0,0,1])) ∧
    R (atSuffix (suffix7 ++ [2,0,0,0,0,1])) < R (atSuffix (suffix7 ++ [2,0,0,0,0])) ∧
    R (atSuffix (suffix7 ++ [2,0,0,0,0])) < OmegaY.PTO.Fair.gamma 2 1 ∧
    OmegaY.PTO.Fair.gamma 2 1 < b 3 ∧ b 3 < omegaType := window

#print axioms H_path
#print axioms G_path
#print axioms H_eq
#print axioms G_eq
#print axioms triple
#print axioms G_op
#print axioms H_op
#print axioms start
#print axioms rep_prefix
#print axioms strict
#print axioms limits
#print axioms window
#print axioms addresses
end
end OmegaExit
