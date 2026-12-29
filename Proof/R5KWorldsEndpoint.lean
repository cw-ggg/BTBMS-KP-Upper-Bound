import R5KWorldsOpen

/-! Strict bound using only the local open rules. The language can depend on
this proof and route. Neither a semantic root nor a rank map is supplied. -/
set_option autoImplicit false
namespace R5KWorlds
open R5KTriple R5KCollapse QB QB.History OmegaY.PTO.Gap
open OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin GapStudy.Separation OneY.PairPTO
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic NumF

noncomputable abbrev run (L k : ℕ) := FairRun.route (bank L (k+9)+2)

def OpenDerivation (Q : Declared.Order) : Prop :=
  ∃ L k, 5 ≤ L ∧ ∃ (T : Type) (B : Syntax (run L k) T) (e : Numerals B),
    ∀ (i : ℕ) (v : World (run L k)), v.S.Nonempty →
      B.Proof v (Z (bank L k)) {(true,e.tag (.num i)),(true,e.tag (noneLeast Q))}

theorem strict_of_open {Q : Declared.Order} (wo : IsWellOrder R4Forest.Below (· < ·))
    (d : OpenDerivation Q) : Q.otp < R4Forest.strictRank wo := by
  obtain ⟨L,k,len,T,B,e,t⟩ := d
  have m : Moves (run L k) := moves (FairRun.fair _)
  obtain ⟨p,v,h,paid⟩ := paid_start L k
  apply R5KWorlds.strict Q wo (v := v)
  intro i
  apply le_of_not_gt
  intro high
  obtain ⟨w,l,r,u,b⟩ := e.countermodel m len (start_lose h high) (paid i) i (Finset.mem_singleton_self _)
  have nz : w.S.Nonempty := r.imp (fun _ j => j.1)
  apply (t i w nz).closed m l r
  intro s a j
  rcases Set.mem_insert_iff.mp j with k|k
  · cases k; exact u
  cases Set.mem_singleton_iff.mp k
  exact b

theorem upper_of_open (wo : IsWellOrder R4Forest.Below (· < ·))
    (compile : R5KUpper.Compile OpenDerivation) : Bare.pto Schema.KNamed ≤ R4Forest.strictRank wo := by
  apply Bare.pto_le
  intro Q pr
  obtain ⟨F,fin,sub,_,proof⟩ := PureProof.guarded Q pr
  exact (strict_of_open wo (compile Q F fin sub proof)).le

#print axioms strict_of_open
#print axioms upper_of_open
end R5KWorlds
