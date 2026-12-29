import R5KBandsIteratePhase
import R5KBandsAudit

/-! 同码真截段，在任意旧名单后连同宿主一次放入；另给边界失败时的同码区间。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsIterate
open Ordinal OneY.PairPTO OneY.PairPTO.Calibration OmegaY.PTO Gap R5KFullRoute
open R5KIndexedHost (RealSource exactSource)
open R5KBandsAudit (Witness witness)
open R5KPriceRanks.Moving (C val)
open R5KLowerRestart.FairRun
variable {x y : O} {Q : Declared.Order}

theorem heights : omegaType ^ omegaType < epsilonAbove omegaType ∧
    epsilonAbove omegaType < Original.nextLimit omegaType ∧
    Original.nextLimit omegaType < OrdinalBridge.diagonalRank omegaType ∧
    OrdinalBridge.diagonalRank omegaType < cross omegaType ∧
    cross omegaType < limit omegaType ∧ limit omegaType ≤ κ := by
  refine ⟨R5KGraphCeiling.power (epsilonAbove_lt _) (epsilonAbove_fixed _),
    Ordinal.lt_iSup_iff.mpr ⟨2,epsilonAbove_lt _⟩,R5KClosureReview.next_lt _,?_,limit_above _,
    (limitK _).mp R5KStrictFinal.strict⟩
  rw [← diagonal]
  exact (index _) R5KBandsAudit.large

theorem orbit_lt (x : O) (n : ℕ) : cross^[n] x < limit x := by
  apply Ordinal.lt_iSup_iff.mpr
  refine ⟨n+1,?_⟩
  rw [Function.iterate_succ_apply']; exact growth _ _

theorem witnessAt (h : RealSource Q) (l : omegaType ≤ Q.otp) (m : Q.otp ≤ limit omegaType) :
    Witness Q ∧ (OrderD → Hosted Q) := ⟨witness (source h.1) l (handles m),actual m⟩

def Family (P : Declared.Order) (x : O) := ∀ y ≤ x,
    ∃ Q, Slice P Q ∧ RealSource Q ∧ Q.otp = y ∧ Handles Q ∧ (OrderD → Hosted Q) ∧
      (omegaType ≤ y → Witness Q) ∧
      ∃ e : Prior Q ↪r Prior P, ∀ i, (e i).val = i.val

theorem family_of (p : RealSource Q) (h : x < Q.otp) (l : Q.otp ≤ limit omegaType) : Family Q x := by
  intro y b
  obtain ⟨P,s,a⟩ := slice p.1 (b.trans_lt h)
  have r := R5KIndexedHost.real s.2.1.1
  have m := a.le.trans ((b.trans_lt h).le.trans l)
  refine ⟨P,s,r,a,handles m,actual m,fun u => (witnessAt r (u.trans_eq a.symm) m).1,?_⟩
  obtain ⟨same,_,_,z⟩ := s
  let e (i : Row P) : Row Q := ⟨i.val,((z i.val).mp i.property).1⟩
  letI := P.wo
  letI := Q.wo
  have inc : ∀ i j, Prior P i j → Prior Q (e i) (e j) := by
    intro i j t
    unfold Prior at t; rw [same] at t; exact t
  exact ⟨RelEmbedding.ofMonotone e inc,fun _ => rfl⟩

theorem orbit_ge (x : O) (n : ℕ) : x ≤ cross^[n] x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (growth _ _).le

theorem oneCode (h : x < limit omegaType) :
    ∃ (T : Presentation) (P : Declared.Order), NoSearch T.index ∧ RealSource (Declared.ofFull T) ∧
      T.otp < κ ∧ Slice (Declared.ofFull T) P ∧ RealSource P ∧ x < P.otp ∧ P.otp < limit omegaType ∧
      Witness P ∧ (OrderD → Hosted P) ∧ Family P x := by
  obtain ⟨n,t⟩ := Ordinal.lt_iSup_iff.mp h
  let y := cross^[n] omegaType
  obtain ⟨Q,e,p⟩ := exactSource (orbitK R5KStrictFinal.strict n)
  obtain ⟨T,u,r,k,c⟩ := towerWitness p.1 p.1
  have up := ((growth y y).trans (c y e.ge y e.ge)).trans_eq (R5KStrictAudit.full_eq T).symm
  obtain ⟨P,s,m⟩ := slice r.1 up
  have a := R5KIndexedHost.real s.2.1.1
  have b := m.trans_lt (orbit_lt omegaType n)
  have l : omegaType ≤ y := orbit_ge _ _
  have w := witnessAt a (l.trans_eq m.symm) b.le
  exact ⟨T,P,u,r,k,s,a,t.trans_eq m.symm,b,w.1,w.2,family_of a (t.trans_eq m.symm) b.le⟩

theorem actualInterval (l : omegaType ≤ x) (h : x < limit omegaType) :
    ∃ Q, Q.otp = x ∧ RealSource Q ∧ Witness Q ∧ (OrderD → Hosted Q) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,s⟩ := oneCode h
  obtain ⟨Q,_,p,e,_,a,t,_⟩ := s x le_rfl
  exact ⟨Q,e,p,t l,a⟩

theorem exactHandles (o : OrderD) :
    (∃ Q : Declared.Order, Q.otp = x ∧ RealSource Q ∧ Handles Q) ↔ x < κ ∧ x ≤ mass o := by
  constructor
  · rintro ⟨Q,rfl,p,h⟩
    exact ⟨Q.bound.trans_lt (paddedK p.1),(R5KFullRoute.exact o).mp h⟩
  rintro ⟨a,b⟩
  obtain ⟨Q,e,p⟩ := exactSource a
  exact ⟨Q,e,p,(R5KFullRoute.exact o).mpr (e.le.trans b)⟩

theorem ceiling_gap (o : OrderD) : ceiling o < cross (cutRank o) := by
  have m : omega0 < cutRank o := R5KBandsAudit.large.trans (start o)
  have l := epsilonAbove_lt (cutRank o)
  have pr := isPrincipal_add_omega0_opow (epsilonAbove (cutRank o))
  rw [epsilonAbove_fixed] at pr
  rw [(R5KGraphCeiling.gaps o).2.2.2]
  apply (pr l (m.trans l)).trans
  rw [← zero]
  exact (index _) (omega0_pos.trans m)

theorem compare (o : OrderD) :
    (κ ≤ cutRank o ↔ ∀ Q, RealSource Q → Hosted Q) ∧
    (κ ≤ cutRank o ↔ ∀ Q, RealSource Q → Handles Q) ∧
    (κ ≤ cutRank o ↔ ∀ Q, RealSource Q → ∃ n, Erase Q n) ∧
    (cutRank o < κ ↔ limit (cutRank o) ≤ κ) ∧
    (κ ≤ cutRank o ∨ ceiling o < κ) := by
  have host (h : κ ≤ cutRank o) (Q) (a : RealSource Q) : Hosted Q :=
    hosted o ((Q.bound.trans_lt (paddedK a.1)).trans_le h)
  have played (Q : Declared.Order) (a : Hosted Q) : Handles Q :=
    (R5KFullRoute.exact o).mpr (((iff_hosted o).mp a).trans (mass_lt o)).le
  have erase (Q) (a : RealSource Q) (p : Handles Q) : ∃ n, Erase Q n :=
    (finite_iff o a.1).mpr (((R5KFullRoute.exact o).mp p).trans_lt
      ((lt_add_iff_pos_right _).mpr omega0_pos))
  have hi (h : cutRank o < κ) : ceiling o < κ := (ceiling_gap o).trans (towerK h h)
  have back (h : ∀ Q, RealSource Q → ∃ n, Erase Q n) : κ ≤ cutRank o := by
    by_contra! b
    obtain ⟨Q,e,r⟩ := exactSource (hi b)
    exact e.not_lt ((finite_iff o r.1).mp (h Q r))
  exact ⟨⟨host,fun h => back fun Q a => erase Q a (played Q (h Q a))⟩,
    ⟨fun h Q a => played Q (host h Q a),fun h => back fun Q a => erase Q a (h Q a)⟩,
    ⟨fun h Q a => erase Q a (played Q (host h Q a)),back⟩,limitK _,(le_or_gt κ (cutRank o)).imp_right hi⟩

theorem failureCover (o : OrderD) (h : cutRank o < κ) (b : x < limit (cutRank o)) :
    ∃ T : Presentation, NoSearch T.index ∧ RealSource (Declared.ofFull T) ∧ x < T.otp ∧ T.otp < κ ∧
      ∀ y ≤ x, ∃ Q, Slice (Declared.ofFull T) Q ∧ RealSource Q ∧ Q.otp = y ∧
        (Hosted Q ↔ y < cutRank o) ∧ (Handles Q ↔ y ≤ mass o) ∧
        ((∃ n, Erase Q n) ↔ y < ceiling o) ∧ (threshold o ≤ y → ¬graph.Script o Q) := by
  obtain ⟨P,e,p⟩ := exactSource (b.trans_le ((limitK _).mp h))
  obtain ⟨T,n,t,k,a⟩ := towerWitness p.1 p.1
  have l := (growth x x).trans (a x e.ge x e.ge)
  refine ⟨T,n,t,l,k,?_⟩
  intro y r
  obtain ⟨Q,s,f⟩ := slice t.1 ((r.trans_lt l).trans_eq (R5KStrictAudit.full_eq T).symm)
  refine ⟨Q,s,R5KIndexedHost.real s.2.1.1,f,?_⟩
  rw [← f]
  exact ⟨iff_hosted o,R5KFullRoute.exact o,finite_iff o s.2.1.1,
    fun u g => u.not_gt (R5KGraphCeiling.script g)⟩
end R5KBandsIterate
