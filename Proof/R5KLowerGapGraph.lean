import R5KLowerGapRestart
import R5KLowerGapRead

/-! Singleton reflection at the literal prices J. The same cap and the same
initial edge are used before selecting any member of the KNamed spectrum. -/
set_option autoImplicit false
namespace R5KLowerGap
open BTBMS Ordinal R5KWorlds R4Logic OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin GapStudy.Separation
noncomputable section
variable {X W : Type} [LinearOrder X] {b : X}

/-- Restriction of the permanent graph to the support-free prices used here. -/
structure Graph (b : X) where
  a : Set.Iio b
  edge : Key → X → X → Prop
  initial : edge top a.val b
  reflect : ∀ {u v q} (i : ℕ), edge q u v → mark < q → J i < q → ∃ x, x < u ∧ edge (J i) x u

namespace Graph
variable (G : Graph b)

theorem pair (n : ℕ) : ∃ p v : Set.Iio b, p < v ∧ v < G.a ∧ G.edge (J n) p.val v.val := by
  have h := between (n+1)
  obtain ⟨v,l,e⟩ := G.reflect (n+1) G.initial (h.1.trans h.2) h.2
  obtain ⟨p,k,t⟩ := G.reflect n e h.1 (prices (Nat.lt_succ_self n))
  exact ⟨⟨p,(k.trans l).trans G.a.property⟩,⟨v,l.trans G.a.property⟩,k,l,t⟩

abbrev pos (o : IsWellOrder (Set.Iio b) (· < ·)) := @Ordinal.typein _ (· < ·) o

/-- A single public arena is fixed for all Q. Its tag interpretation only
sees a valuation and formula. Private proofs can vary with each input. -/
structure Public (W : Type) (o : IsWellOrder (Set.Iio b) (· < ·)) where
  game : Arena (Set.Iio b) W
  rules : game.Rules (pos o)
  start : ∀ k, ∃ n, ∀ p v : Set.Iio b, p < v → G.edge (J n) p.val v.val →
    ∀ i, ∃ w, game.endAt w = v ∧ game.nums w = {i} ∧ game.pay k w

variable {G} {o : IsWellOrder (Set.Iio b) (· < ·)}

theorem from_proof (A : G.Public W o) {Q : Declared.Order} {k : ℕ}
    (paid : A.game.ClosedAt (pos o) Q k) : Q.otp ≤ pos o G.a := by
  letI := o
  obtain ⟨n,start⟩ := A.start (k+9)
  obtain ⟨p,v,l,m,e⟩ := G.pair n
  have inc : StrictMono (pos o) := fun _ _ t => (typein_lt_typein _).mpr t
  exact (Arena.read A.rules inc paid (start p v l e)).trans (Order.succ_le_iff.mpr (inc m))

/-- The finite pure premise is produced here from the actual named proof. -/
theorem named (A : G.Public W o)
    (compile : R5KUpper.Compile (fun Q => ∃ k, A.game.ClosedAt (pos o) Q k)) :
    Bare.pto Schema.KNamed ≤ pos o G.a := by
  apply Bare.pto_le
  intro Q pr
  obtain ⟨F,fin,sub,_,proof⟩ := PureProof.guarded Q pr
  obtain ⟨_,c⟩ := compile Q F fin sub proof
  exact from_proof A c

variable (G)

def Compiled (a : Acc BTBMS.Std.lt tip) (r : Restart b) :=
  let o := (r.bound a).choose
  ∃ (W : Type) (A : G.Public W o),
    R5KUpper.Compile (fun Q => ∃ k, A.game.ClosedAt (pos o) Q k)

theorem localStrict (a : Acc BTBMS.Std.lt tip) (r : Restart b) (c : G.Compiled a r) :
    Bare.pto Schema.KNamed < rho a := by
  letI := (r.bound a).choose
  obtain ⟨_,A,compile⟩ := c
  exact (named A compile).trans_lt ((typein_lt_type _ G.a).trans_le (r.bound a).choose_spec)

theorem whole (wo : IsWellOrder BTBMS.Std BTBMS.Std.lt) (r : Restart b)
    (c : G.Compiled (wo.wf.apply tip) r) :
    letI := wo
    Bare.pto Schema.KNamed < typein BTBMS.Std.lt tip ∧
    typein BTBMS.Std.lt tip < typein BTBMS.Std.lt fourth ∧
    typein BTBMS.Std.lt fourth < type BTBMS.Std.lt := by
  letI := wo
  exact ⟨(G.localStrict _ r c).trans_eq (rank_eq wo), (typein_lt_typein _).mpr star_lt,
    typein_lt_type _ fourth⟩

universe u
theorem mahlo (h : ∀ n : ℕ, ∃ κ : Cardinal.{u}, IsWeaklyMahlo n κ) (r : Restart b)
    (c : G.Compiled (acc (h 3)) r) :
    Bare.pto Schema.KNamed < @Ordinal.type _ BTBMS.Std.lt (BTBMS.std_isWellOrder h) := by
  obtain ⟨a,m,t⟩ := G.whole (BTBMS.std_isWellOrder h) r c
  exact a.trans (m.trans t)

#print axioms pair
#print axioms localStrict
#print axioms whole
#print axioms mahlo
end Graph
end
end R5KLowerGap
