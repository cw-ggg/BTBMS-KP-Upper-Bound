import R5KHostForestEnds

/-! 全域容量的单块、双票及相邻种子。判据保留同一程序和所有实际票号。 -/
set_option autoImplicit false
noncomputable section
namespace R5KHostForest
open OneY.PairPTO OneY.PairPTO.ACA Calibration OmegaY.PTO.Gap Ordinal
open R5KFullRoute R5KUniformSource R5KFairOrdinary
open R5KLowerGap (fourth)
open R5KWideTransfer (Game Step count iff_game Delivery Pack deliver)
open R5KGraphCeiling (Check check_iff)
open R5TRExtraComplete (globalWO)
open scoped Classical Ordinal

variable {E : BTBMS.Std} {a b m n : ℕ} {x : O}

theorem endpoint (lo : ω ≤ x) : (∃ a, test a ∧ massAt a = x) ↔ x < κ := by
  constructor
  · rintro ⟨a,v,rfl⟩; exact mass_low v
  intro h
  let f := family lo h
  obtain ⟨i,_,v⟩ := f.later 0
  exact ⟨_,v,f.atTicket v⟩

theorem pair (p : test a) (q : test b) (l : a < b) :
    ∃ Q, SourceTree Q ∧ Q.rel = host.rel ∧ Q.otp = massAt a + massAt b ∧
      ∀ i, inside Q i ↔ key i = a ∨ key i = b := by
  rw [mass_of p,mass_of q]
  exact (extract p).join (extract q) l

theorem conflict (lo : ω ≤ count E) (h : count E < κ) :
    ∃ f : Family (count E),
    (∀ n, test (f.label n) → ∃ s : Piece (f.label n), Game E s.seq ∧ s.seq.otp = count E) ∧
    ∀ i j, test (f.label i) → test (f.label j) → f.label i < f.label j →
      ∃ Q, SourceTree Q ∧ Q.rel = host.rel ∧ ¬Game E Q ∧
        ∀ r, inside Q r ↔ key r = f.label i ∨ key r = f.label j := by
  let f := family lo h
  refine ⟨f,fun i p => ?_,fun i j p q l => ?_⟩
  · have e := (mass_of p).symm.trans (f.atTicket p)
    exact ⟨extract p,iff_game.mpr e.le,e⟩
  obtain ⟨Q,t,r,e,k⟩ := pair p q l
  rw [f.atTicket p,f.atTicket q] at e
  exact ⟨Q,t,r,fun g => (lt_add_of_pos_right _ (omega0_pos.trans_le lo)).not_ge
    (e.ge.trans (iff_game.mp g)),k⟩

theorem difficult (lo : ω ≤ count E) (h : count E < κ) :
    ∃ f : Family (Order.succ (count E)), ∀ n, test (f.label n) →
      ∃ s : Piece (f.label n), ¬Game E s.seq ∧ ∀ Q, Slice s.seq Q → Game E Q := by
  let f := family (lo.trans (Order.le_succ _)) (next_lt h)
  refine ⟨f,fun n v => ?_⟩
  let s := extract v
  have e : s.seq.otp = Order.succ (count E) := (mass_of v).symm.trans (f.atTicket v)
  exact ⟨s,fun p => (Order.lt_succ _).not_ge (e.ge.trans (iff_game.mp p)),
    fun _ q => iff_game.mpr (Order.lt_succ_iff.mp ((slice_lt q).trans_eq e))⟩

/-- 这一步只用普通秩。原程序的全部票重复出现，逐个正好在相邻种子之间。 -/
theorem ordinaryGap (m : ℕ) (hm : 4 ≤ m) (h : ρ (seed m) < κ) :
    ∃ f : Family (Order.succ (ρ (seed m))), ∀ n, test (f.label n) →
      ∃ s : Piece (f.label n), ¬Check (Prior s.seq) (below m) ∧
        Check (Prior s.seq) (below (m+1)) ∧
        ∀ Q, Slice s.seq Q → Check (Prior Q) (below m) := by
  letI := globalWO
  have b : ρ fourth ≤ ρ (seed m) := (typein_le_typein _).mpr
    (R5AdmissibleDomain.seed_strict.monotone hm).not_gt
  have lo := (wide.1.trans wide.2.1).trans_le (R5KWideSeed.product.1.trans
    (R5KWideSeed.product.2.1.le.trans b))
  let f := family (lo.le.trans (Order.le_succ _)) (next_lt h)
  refine ⟨f,fun n p => ?_⟩
  let s := extract p
  letI := s.seq.wo
  have e : s.seq.otp = Order.succ (ρ (seed m)) := (mass_of p).symm.trans (f.atTicket p)
  have r : ρ (seed m) < ρ (seed (m+1)) := (typein_lt_typein _).mpr
    (R5AdmissibleDomain.seed_strict (Nat.lt_succ_self _))
  refine ⟨s,fun g => (Order.lt_succ _).not_ge (e.ge.trans ((check_iff.mp g).trans_eq
    (type_subrel _ _))),check_iff.mpr ((e.le.trans (Order.succ_le_iff.mpr r)).trans_eq
      (type_subrel _ _).symm),?_⟩
  intro Q u
  letI := Q.wo
  exact check_iff.mpr ((Order.lt_succ_iff.mp ((slice_lt u).trans_eq e)).trans_eq
    (type_subrel _ _).symm)

/-- 见证重复跳过任意有限的先前票据，并非同一份证明对应不同的比较码。 -/
theorem everySeed (h : B ≤ κ) (m : ℕ) (l : 4 ≤ m) :
    ∃ f : Family (Order.succ (ρ (seed m))), ∀ k, ∃ n, k < f.label n ∧
      test (f.label n) ∧ ∃ s : Piece (f.label n), ¬Check (Prior s.seq) (below m) ∧
        Check (Prior s.seq) (below (m+1)) := by
  letI := globalWO
  obtain ⟨f,v⟩ := ordinaryGap m l ((typein_lt_type _ _).trans_le h)
  refine ⟨f,fun k => ?_⟩
  obtain ⟨n,b,p⟩ := f.later k
  obtain ⟨s,g,r,_⟩ := v n p
  exact ⟨n,b,p,s,g,r⟩

theorem belowOld (l : massAt a < old) : repeatable budget a := by
  have p : 0 < M := by
    letI := o
    exact zero_le.trans_lt (typein_lt_type _ R5KLowerRestart.FairRun.graph.a)
  obtain ⟨z,r,u⟩ := ((isNormal_mul_right p).lt_iff_exists_lt isSuccLimit_omega0).mp l
  have k : massAt a * ω ≤ M * z * ω := mul_le_mul_left u.le _
  have t : 0 < z := by
    by_contra! e
    rw [nonpos_iff_eq_zero.mp e,mul_zero] at u
    exact u.not_ge zero_le
  rw [mul_assoc,mul_omega0 t r] at k
  exact repeats_iff.mpr (k.trans (wide.2.2.trans gain.le))

theorem includes (v : R5KHostAddress.Approved a) : repeatable budget a := by
  apply belowOld
  rw [mass_of v.1]
  exact (lt_of_not_ge fun h => (extract v.1).unapproved h v).trans wide.2.1

/-- 同一实际落点对应唯一最小下标地址。账本在后给的每一步中仍可增加。 -/
theorem Placed.paths {Q : Declared.Order} {z : ℕ → BTBMS.Std} (p : Placed E Q z) :
    ∃ f : Row Q → List ℕ,
      (∀ i, f i ≠ [] ∧ R5KWideSeed.Path E.val (z i.val).val (f i) ∧
        ∀ L : Pack, ∃ k, ∀ t ≥ k, Delivery E (z i.val) L t) ∧
      (∀ i j, KB.Before (f i) (f j) ↔ Prior Q i j) ∧
      ∀ i j, Prior Q i j → ∀ L : Pack, ∃ k, ∀ t ≥ k, Delivery (z j.val) (z i.val) L t := by
  letI := Q.wo
  letI := globalWO
  let g : Prior Q ↪r R5KWideSeed.prior E := RelEmbedding.ofMonotone
    (fun i : Row Q => (⟨z i.val,(p.1 i).1⟩ : R5KWideSeed.Below E)) (fun i j h => (p.2 i j h).1)
  exact ⟨fun i => R5KWideSeed.address (g i),fun i =>
    ⟨R5KWideSeed.address_ne (g i),R5KWideSeed.address_spec (g i),deliver (p.1 i)⟩,
    fun i j => ((R5KWideSeed.address_spec (g i)).compare (R5KWideSeed.address_spec (g j))).trans
      g.map_rel_iff,fun i j h => deliver (p.2 i j h)⟩
end R5KHostForest
