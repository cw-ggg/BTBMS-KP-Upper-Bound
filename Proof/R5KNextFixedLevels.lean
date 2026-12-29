import R5KNextFixedRead
set_option autoImplicit false
noncomputable section
namespace R5KNextFixed
open R5KLowerRestart R5KLowerRestart.Inner R5KLowerGap R5KVarySeed Ordinal BTBMS
open R5KFairLevels (O nextRow)
open R5KFairCompile (OrderD)
open R5KLowerRestart.FairRun (graph)
open OmegaY.PTO.Gap
open Game (Force)
open Strip (E normalE)
variable {b n : ℕ} {α : O} {Q : Declared.Order}

/-- J 的任意后缀是无余行的路径。 -/
theorem ladderPath (b n i : ℕ) : ladder i (b+n) = ladder i b ++
    (List.range n).map (nextRow (b+1) (i+4) []) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,ladder_next,ih,List.range_succ,List.map_append,List.append_assoc]
    simp [nextRow,push,Nat.add_right_comm]

theorem moreReady {P : Family 0} (h : FitsPath P (fun i => i+3+1) n) (b : ℕ) :
    Ready P (b+1) (J b) (J (b+n)) := by
  obtain ⟨m,f⟩ := h
  intro u
  let i := m+u
  have g := ladder_history i (b+n)
  have e := ladder_key i (b+n)
  rw [ladderPath] at g e
  have p := f i (by unfold i; omega) (b+1) 0 []
  simp only [Nat.add_zero,Nat.zero_add] at p
  exact ⟨i,by unfold i; omega,ladder i b,_,by simp [ladder],p,g,ladder_key _ _,e⟩

def stage (n : ℕ) : O := E^[n+1] (Order.succ (Z 3))

theorem stageEq (n : ℕ) : stage n = E (E^[n] (Order.succ (Z 3))) := Function.iterate_succ_apply' ..

theorem stageFixed (n : ℕ) : omega0 ^ stage n = stage n := by rw [stageEq,Strip.fixedE]

theorem stageLarge (n : ℕ) : omega0 < stage n := by rw [stageEq]; exact Strip.large _

theorem four : (4 : O) = Order.succ 3 := by simpa using R5KFairCompile.castNext 3

theorem cofinal (l : α < Z 4) : ∃ n, α < stage n := by
  have eq : Z 4 = nfp E (Order.succ (Z 3)) := by
    rw [four,Z,deriv_succ]
  rw [eq] at l
  obtain ⟨n,h⟩ := lt_nfp_iff.mp l
  refine ⟨n,?_⟩
  rw [stageEq]; exact h.trans_le (normalE.strictMono.id_le _)

theorem stageLt (n : ℕ) : stage n < Z 4 := by
  induction n with
  | zero =>
    have a := (limitZ 4).succ_lt (normalZ.strictMono (show (3 : O) < 4 by rw [four]; exact Order.lt_succ _))
    exact (normalE.strictMono a).trans_eq (fixedZ _)
  | succ n ih => rw [stageEq]; exact (normalE.strictMono ih).trans_eq (fixedZ _)

theorem stages (h : Force (J b) α) (p : 0 < α) (n : ℕ) :
    Force (J (b+(2+(n+1)))) (α * stage n) := by
  obtain ⟨F,g,m⟩ := nextPath (series 3) 0 (n+1)
  have u := g.force (moreReady m b) (Nat.succ_pos _) h p
  rw [← stageFixed n]; exact u

theorem stageForce (n : ℕ) : Force (J (15+(2+(n+1)))) (stage n) := by
  simpa using stages Game.one one_pos n

theorem forceTop : Force top (Z 4) := by
  refine ⟨⟨⟨0,.initial⟩,(between 14).2.le⟩,?_⟩
  intro B o ρ Q s d earn u bad
  apply le_of_not_gt
  intro low
  have norm := isNormal_add_right d
  obtain ⟨a,l,r⟩ := (norm.lt_iff_exists_lt (limitZ 4)).mp low
  obtain ⟨n,t⟩ := cofinal l
  have q := stageForce n
  exact (r.trans (norm.strictMono t)).not_ge (q.add earn u (Game.reset bad q.toValid (between _).2 1))

theorem scriptAt (o : OrderD) (h : Force (J n) α) (e : omega0 ^ α = α) (a : omega0 < α)
    (l : Q.otp ≤ α) : graph.Script o Q := by
  have p := isPrincipal_add_omega0_opow α
  rw [e] at p
  exact Game.scriptAt h (((R5KFairLevels.padding Q).trans
    (add_le_add_right l omega0)).trans_eq (p.add_eq_right a)) o

theorem script16 (o : OrderD) (l : Q.otp ≤ Z 3) : graph.Script o Q :=
  scriptAt o force16 (fixed _) ((Strip.large _).trans_eq (fixedZ _)) l

theorem script (o : OrderD) (l : Q.otp < Z 4) : graph.Script o Q := by
  obtain ⟨n,u⟩ := cofinal l
  exact scriptAt o (stageForce n) (stageFixed n) (stageLarge n) u.le

#print axioms script16
#print axioms script
#print axioms forceTop

theorem surpass : R5KVarySeed.Fixed.cap < Z 1 := by
  have l : Strip.zeta < Z 1 := zeta.symm.trans_lt (normalZ.strictMono zero_lt_one)
  have p := isPrincipal_mul_omega0_opow_opow (Z 1)
  rw [fixed,fixed] at p
  have u := (isNormal_opow one_lt_omega0).strictMono (p l (Strip.omegaZeta.trans l))
  rw [opow_mul,R5KVarySeed.Fixed.fixed,fixed] at u
  exact u

theorem oldScript (o : OrderD) (l : Q.otp ≤ R5KVarySeed.Fixed.cap) : graph.Script o Q := by
  apply script16 o
  have t : (1 : O) ≤ 3 := by simp
  exact (l.trans surpass.le).trans (normalZ.strictMono.monotone t)

#print axioms surpass
#print axioms oldScript
end R5KNextFixed
