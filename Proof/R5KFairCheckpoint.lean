import R5KFairCheckpointTest
import R5KFairSelect
set_option autoImplicit false
noncomputable section
namespace R5KFairCheckpoint
open R5KLowerGap R5KLogic R5KWorlds Ordinal
open R5KFairCompile (OrderD Inc bank width)
open R5KFairAudit (fuel emptyB)
open R5KFairLevels (O)
open R5KLowerRestart.FairRun (graph order fits)
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin R4Logic GapStudy.Separation
variable {o : OrderD} {n i : ℕ} {Q : Declared.Order} {α β : O}

abbrev target := Bare.pto Schema.KNamed

def Both (o : OrderD) (Q : Declared.Order) (i : ℕ) :=
  ∀ n, Charge o n Q i ∧ R5KFairSpan.Charged o n Q i

/-- Price, valuation and world may differ between the two tests. -/
def Reached (o : OrderD) (β : O) :=
  (∃ n α, CheckPoint o n α ∧ β < Order.succ α * upper) ∨
  (∃ n α, R5KFairSpan.CheckPoint o n α ∧ β < Order.succ α * mass)

def Cofinal (o : OrderD) := ∀ β < target, Reached o β

theorem excludes (r : Reached o β) (l : rank Q i ≤ β) : ¬Both o Q i := by
  intro a
  rcases r with ⟨n,α,t,h⟩|⟨n,α,t,h⟩
  · obtain ⟨b,_,g,k⟩ := t.boost h
    exact k.not_ge ((floor g (a b).1).trans l)
  have pos : 0 < Order.succ α := bot_le.trans_lt (Order.lt_succ _)
  have norm := (isNormal_mul_right pos).comp (isNormal_opow one_lt_omega0)
  obtain ⟨x,m,z⟩ := (norm.lt_iff_exists_lt isSuccLimit_omega0).mp h
  obtain ⟨k,rfl⟩ := lt_omega0.mp m
  exact z.not_ge (((t.gain.iter pos k).floor (a _).2).trans l)

theorem fromSource (pr : Bare.proves Schema.KNamed Q) (no : ¬Both o Q i) : Reached o (rank Q i) := by
  unfold Both at no
  push Not at no
  obtain ⟨n,t⟩ := no
  have pos : 0 < Order.succ (rank Q i) := bot_le.trans_lt (Order.lt_succ _)
  have bump {x : O} (p : 0 < x) : rank Q i < Order.succ (rank Q i) * x := by
    have le : 1 ≤ x := by
      rw [← show Order.succ (0 : O) = 1 from zero_add _]; exact Order.succ_le_iff.mpr p
    apply (Order.lt_succ _).trans_le
    simpa using (isNormal_mul_right pos).strictMono.monotone le
  by_cases a : Charge o n Q i
  · right
    obtain ⟨F,d,m,fin,sub,_,ht,cut⟩ := finite_budget (root_of_proof Q pr)
    let L := width Q m
    let b := max n (bank L (fuel L m))
    have pay : bank L (fuel L m) ≤ b := le_max_right ..
    refine ⟨b,rank Q i,⟨Q,i,F,d,L,m,fin,sub,ht,cut,le_rfl,pay,le_rfl,?_⟩,
      bump (opow_pos _ omega0_pos)⟩
    intro h
    exact t a (((R5KFairSpan.tested d ht cut le_rfl pay).mp h).lower (le_max_left ..))
  exact .inl ⟨n,rank Q i,⟨Q,i,pr,le_rfl,a⟩,bump (bot_le.trans_lt larger)⟩

theorem sourceAt (h : β < target) :
    ∃ Q : Declared.Order, ∃ i, Bare.proves Schema.KNamed Q ∧ rank Q i = β := by
  obtain ⟨Q,p,k⟩ : ∃ Q, Bare.proves Schema.KNamed Q ∧ β < Q.otp := by
    by_contra! no; exact h.not_ge (Bare.pto_le no)
  letI := Q.full.wo
  obtain ⟨i,e⟩ := typein_surj Q.full.lt (k.trans_le Q.bound)
  exact ⟨Q,i,p,e⟩

theorem exactTest (h : β < target) : Reached o β ↔
    ¬∃ Q i, Bare.proves Schema.KNamed Q ∧ rank Q i = β ∧ Both o Q i := by
  constructor
  · rintro r ⟨Q,i,_,e,a⟩; exact excludes r e.le a
  intro no
  obtain ⟨Q,i,p,e⟩ := sourceAt h
  rw [← e]
  exact fromSource p fun a => no ⟨_,_,p,e,a⟩

theorem bothAbove (l : Inc o graph.a ≤ rank Q i) : Both o Q i := by
  intro n
  refine ⟨launch l n,?_⟩
  letI := o
  obtain ⟨p,v,pv,va,e⟩ := graph.pair (bank 5 (n+9))
  have hi : Inc o v < rank Q i := ((typein_lt_typein _).mpr va).trans_le l
  obtain ⟨_,s⟩ := R5KFairAudit.launch le_rfl pv e hi
  have pay := R5KFairAudit.paid s
  obtain ⟨_,_,_,_,_,_,_,t⟩ := s
  exact ⟨_,_,(t emptyB).2,pay.lower (by unfold bank; omega)⟩

theorem cover (h : Cofinal o) : target ≤ Inc o graph.a := by
  by_contra! l
  obtain ⟨Q,i,_,e⟩ := sourceAt l
  exact excludes (h _ l) e.le (bothAbove e.ge)

theorem compare (ac : Acc BTBMS.Std.lt tip) (h : Cofinal (order ac)) : target < rho ac := by
  letI := order ac
  exact (cover h).trans_lt ((typein_lt_type _ graph.a).trans_le (fits ac))

theorem Both.noAdaptive (a : Both o Q i) (F : Set Formula) : ¬R5KFairSelect.Adaptive o Q F := by
  intro h
  obtain ⟨k,t⟩ := R5KFairSelect.adaptive_bound h
  obtain ⟨ρ,w,c,p⟩ := (a (bank 5 k)).2
  exact t ρ i w c.lose p c.num c.bad

theorem Both.high (a : Both o Q i) : upper ≤ rank Q i := by
  by_contra! l
  obtain ⟨m,t⟩ := cofinalStage l
  exact t.not_ge (floor (forceStage m) (a _).1)

theorem Both.above {P : Declared.Order} {j : ℕ} (a : Both o Q i) (l : rank Q i ≤ rank P j) :
    Both o P j := fun n => ⟨(a n).1.above l,(a n).2.above l⟩

theorem boundary (h : ¬Cofinal o) : ∃ δ < target, upper ≤ δ ∧ δ ≤ Inc o graph.a ∧
    (∀ Q i, Both o Q i ↔ δ ≤ rank Q i) ∧ (∀ x < target, Reached o x ↔ x < δ) ∧
    (∀ Q i, δ ≤ rank Q i → ∀ F, ¬R5KFairSelect.Adaptive o Q F) := by
  unfold Cofinal at h
  push Not at h
  obtain ⟨x,l,r⟩ := h
  have ex := not_not.mp (mt (exactTest l).mpr r)
  let A := {β : O | ∃ Q i, Bare.proves Schema.KNamed Q ∧ rank Q i = β ∧ Both o Q i}
  obtain ⟨δ,m,minimum⟩ := (wellFounded_lt (α:=O)).has_min A ⟨x,ex⟩
  have low : δ < target := (le_of_not_gt (minimum _ ex)).trans_lt l
  obtain ⟨P,j,pr,e,a⟩ := m
  have law (Q : Declared.Order) (i : ℕ) : Both o Q i ↔ δ ≤ rank Q i := by
    refine ⟨?_,fun k => a.above (e.trans_le k)⟩
    intro b
    by_contra! lt
    obtain ⟨R,z,p,u⟩ := sourceAt (lt.trans low)
    exact minimum _ ⟨R,z,p,u,b.above u.ge⟩ lt
  have top : δ ≤ Inc o graph.a := by
    by_contra! lt
    obtain ⟨R,z,_,u⟩ := sourceAt (lt.trans low)
    exact lt.not_ge (((law R z).mp (bothAbove u.ge)).trans_eq u)
  refine ⟨δ,low,a.high.trans_eq e,top,law,?_,fun Q i b => ((law Q i).mpr b).noAdaptive⟩
  intro y lt
  rw [exactTest lt]
  constructor
  · intro no
    by_contra! b
    obtain ⟨R,z,p,u⟩ := sourceAt lt
    exact no ⟨R,z,p,u,(law R z).mpr (b.trans_eq u.symm)⟩
  rintro b ⟨R,z,_,u,v⟩
  exact b.not_ge (((law R z).mp v).trans_eq u)

#print axioms exactTest
#print axioms compare
#print axioms boundary
end R5KFairCheckpoint
