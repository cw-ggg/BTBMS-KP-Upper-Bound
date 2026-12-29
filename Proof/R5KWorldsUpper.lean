import R5KWorldsTree

/-! The root fee and public depth bound may depend on the proof. -/
set_option autoImplicit false
namespace R5KWorlds.NumF
open R5KTriple R5KCollapse QB QB.History OmegaY.PTO.Gap
open OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin GapStudy.Separation OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic

def initial (Q : Declared.Order) (i : ℕ) : Context := {(true,num i),(true,noneLeast Q)}

def Derivation (Q : Declared.Order) := ∃ L k, 5 ≤ L ∧
  ∀ i, Tree L (Price.top (bank L k)) (initial Q i)

theorem strict_of_tree {Q : Declared.Order} (wo : IsWellOrder R4Forest.Below (· < ·))
    (d : Derivation Q) : Q.otp < R4Forest.strictRank wo := by
  obtain ⟨L,k,len,t⟩ := d
  let P := FairRun.route (bank L (k+9)+2)
  have m : Moves P := moves (FairRun.fair _)
  obtain ⟨p,v,h,paid⟩ := paid_start L k
  apply R5KWorlds.strict Q wo (v := v)
  intro i
  apply le_of_not_gt
  intro high
  obtain ⟨w,l,r,u,b⟩ := counterexample m len (start_lose h high) (paid i) i (Finset.mem_singleton_self _)
  apply (t i).closed m (outer_fee L k) l (by rw [val_top]; exact r)
  intro s a j
  rcases Set.mem_insert_iff.mp j with e|e
  · cases e; exact ⟨Nat.zero_le _,u⟩
  cases Set.mem_singleton_iff.mp e
  exact ⟨len,b⟩

theorem upper (wo : IsWellOrder R4Forest.Below (· < ·)) (compile : R5KUpper.Compile Derivation) :
    Bare.pto Schema.KNamed ≤ R4Forest.strictRank wo := by
  apply Bare.pto_le
  intro Q pr
  obtain ⟨F,fin,sub,_,proof⟩ := PureProof.guarded Q pr
  exact (strict_of_tree wo (compile Q F fin sub proof)).le

#print axioms strict_of_tree
#print axioms upper
end R5KWorlds.NumF
