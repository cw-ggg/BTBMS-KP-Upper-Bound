import R5KNextFixedZeta
set_option autoImplicit false
noncomputable section
namespace R5KNextFixed.Trace
open R5KLowerRestart R5KLowerRestart.Inner R5KLowerGap R5KVarySeed Ordinal
open R5KFairLevels (O nextRow)
open R5KFairSpan (Letters head trace times tower continuous)
variable {k n b : ℕ} {α : O}

def singleValue := Z (2 + tower 2 omega0)

theorem approaching (a : ℕ) (h : α < Z ((a : O) + tower a omega0)) :
    ∃ n : ℕ, α < Z ((a : O) + tower a ((n+1 : ℕ) : O)) := by
  have norm := normalZ.comp ((isNormal_add_right (a : O)).comp (continuous a))
  obtain ⟨r,m,u⟩ := (norm.lt_iff_exists_lt isSuccLimit_omega0).mp h
  obtain ⟨j,rfl⟩ := lt_omega0.mp m
  exact ⟨j,u.trans (norm.strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self j)))⟩

theorem single (k : ℕ) : Flex (plane k [3]) singleValue := by
  apply Flex.lim (limitZ _) (fun n => Z (2 + tower 2 ((n+1 : ℕ) : O)))
  · intro x l
    simpa using approaching 2 (α:=x) (by simpa [singleValue] using l)
  intro n
  have s := R5KFairSpan.Step.cut [] [] 2 (n+1) (by simp)
  apply Flex.via (move s)
  simpa [times,List.flatten_replicate_singleton,List.replicate_succ] using
    enumerate (R5KFairSpan.tall 2 n) 2 k

theorem big : Z 4 < singleValue := by
  apply normalZ.strictMono
  have u : (4 : O) < omega0 := by simpa using natCast_lt_omega0 4
  exact (u.trans_le ((continuous 2).strictMono.id_le _)).trans_le le_add_self

theorem cofinal (h : α < bound) : ∃ n, α < entry n := by
  simpa [entry] using approaching 3 (α:=α) (by simpa [bound] using h)

theorem entryLt (n : ℕ) : entry n < bound :=
  normalZ.strictMono ((isNormal_add_right 3).strictMono
    ((continuous 3).strictMono (natCast_lt_omega0 _)))

theorem fullPath (b n : ℕ) : Ready (plane 0 (List.replicate n 3)) (b+1) (J b) (J (b+n)) := by
  intro i
  have g := ladder_history i (b+n)
  have e := ladder_key i (b+n)
  rw [ladderPath] at g e
  refine ⟨i,le_rfl,ladder i b,_,by simp [ladder],⟨rfl,Nat.zero_le _,?_⟩,g,ladder_key _ _,e⟩
  simp [lit,trace,nextRow,head,List.map_map,Function.comp_def]

open Game (Force)
open R5KFairCompile (D OrderD Inc)
open R5KLowerRestart.FairRun (graph X)
variable {o : OrderD} {x z : D} {y : X}

theorem scale (h : Force (J b) α) (p : 0 < α) : Force (J (b+1)) (α * singleValue) := by
  have a := (single 0).force (fullPath b 1) (Nat.succ_pos _) h p
  rwa [singleValue,fixed] at a

theorem stages (h : Force (J b) α) (p : 0 < α) (n : ℕ) :
    Force (J (b+(n+2))) (α * entry n) := by
  have a := (base n 0).force (fullPath b (n+2)) (Nat.succ_pos _) h p
  rwa [entry,fixed] at a

theorem step (h : Uniform o (J b) α) (p : 0 < α) : Uniform o (J (b+1)) (α * singleValue) := by
  have a := (single 0).credit (fullPath b 1) (Nat.succ_pos _) (prices.monotone (Nat.zero_le _)) h p
  rwa [singleValue,fixed] at a

theorem steps (h : Uniform o (J b) α) (p : 0 < α) (n : ℕ) :
    Uniform o (J (b+(n+2))) (α * entry n) := by
  have a := (base n 0).credit (fullPath b (n+2)) (Nat.succ_pos _) (prices.monotone (Nat.zero_le _)) h p
  rwa [entry,fixed] at a

theorem singleInterval (o : OrderD) (e : graph.edge (J 1) x.val y) (l : z < x) :
    Inc o z + singleValue ≤ Inc o x := by
  have h : Uniform o (J 0) 1 := fun i => R5KVarySeed.unit o i _
  simpa using (step h one_pos).bound e l

theorem interval (o : OrderD) (e : graph.edge (J (n+2)) x.val y) (l : z < x) :
    Inc o z + entry n ≤ Inc o x := by
  have h : Uniform o (J 0) 1 := fun i => R5KVarySeed.unit o i _
  have v := steps h one_pos n
  rw [Nat.zero_add,one_mul] at v
  exact v.bound e l

theorem force16 : Force (J 16) singleValue := by simpa using scale Game.one one_pos

theorem stageForce (n : ℕ) : Force (J (15+(n+2))) (entry n) := by
  simpa using stages Game.one one_pos n

theorem forceTop : Force top bound := by
  refine ⟨⟨⟨0,.initial⟩,(between 14).2.le⟩,?_⟩
  intro B o ρ Q s d earn u bad
  apply le_of_not_gt
  intro low
  have norm := isNormal_add_right d
  obtain ⟨a,l,r⟩ := (norm.lt_iff_exists_lt (show Order.IsSuccLimit bound from limitZ _)).mp low
  obtain ⟨n,t⟩ := cofinal l
  have q := stageForce n
  exact (r.trans (norm.strictMono t)).not_ge (q.add earn u (Game.reset bad q.toValid (between _).2 1))

open OmegaY.PTO.Gap
variable {Q : Declared.Order}

theorem script16 (o : OrderD) (l : Q.otp ≤ singleValue) : graph.Script o Q :=
  scriptAt o force16 (fixed _) ((Strip.large _).trans_eq (fixedZ _)) l

theorem script (o : OrderD) (l : Q.otp < bound) : graph.Script o Q := by
  obtain ⟨n,u⟩ := cofinal l
  exact scriptAt o (stageForce n) (fixed _) ((Strip.large _).trans_eq (fixedZ _)) u.le

#print axioms big
#print axioms script16
#print axioms script
#print axioms forceTop
#print axioms interval
end R5KNextFixed.Trace
