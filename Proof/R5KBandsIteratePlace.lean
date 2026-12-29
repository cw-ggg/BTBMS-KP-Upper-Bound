import R5KBandsIterateClosure
import R5KPriceRanksLocal

/-! 在任意旧名单之后安放整个真声明域。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsIterate
open R5KLowerRestart R5KLowerRestart.FairRun OmegaY.PTO Gap R5KFullRoute Ordinal
open R5KPriceRanks.Moving (C val)
variable {Q : Declared.Order} {ξ γ : O}

def Hosted (Q : Declared.Order) := ∀ S : List C, ∃ p E, Root p p E ∧ (∀ z ∈ S, z < p) ∧
  ∃ f : Row Q → C, (∀ i, (∀ z ∈ S, z < f i) ∧ f i < p) ∧
    (∀ i j, f i < f j ↔ Prior Q i j) ∧
    ∀ i (s : ℕ), (val (f i)).born ≤ s → ∀ j, Prior Q j i →
      ∃ t, (val (f j)).born ≤ t ∧ Drop (FairRun.route.graph s) (FairRun.route.pos (val (f i)) s)
        (FairRun.route.graph t) (FairRun.route.pos (val (f j)) t)

theorem add (o : OrderD) (l : ξ < cutRank o) (m : γ < cutRank o) : ξ + γ < cutRank o := by
  obtain ⟨p,_,_,h,_,b,u,_⟩ := joint o _ (max_lt l m) []
  have pr := isPrincipal_add_omega0_opow (pos o p)
  rw [show omega0 ^ pos o p = pos o p from fixed o h.strong 0] at pr
  obtain ⟨s,t⟩ := max_lt_iff.mp (max_lt_iff.mp b).2
  exact (pr s t).trans u

theorem hosted (o : OrderD) (l : Q.otp < cutRank o) : Hosted Q := by
  letI := o
  letI := Q.wo
  intro S
  obtain ⟨v,_,_,s⟩ := supply 1 S
  obtain ⟨p,E,_,r,_,h,_,_⟩ := joint o _ (add o (under o v) l) S
  have top := (max_lt_iff.mp h).2
  have bound (i : Row Q) : pos o v + rank Q i < pos o p :=
    (add_lt_add_right (typein_lt_type (Prior Q) i) _).trans top
  choose f e using fun i => name o ((bound i).trans (under o p))
  have ord (i j) : f i < f j ↔ Prior Q i j := by
    rw [← (inc o).lt_iff_lt,e,e,(isNormal_add_right _).strictMono.lt_iff_lt,typein_lt_typein]
  have vlow : v < p := (inc o).lt_iff_lt.mp ((self_le_add_right ..).trans_lt top)
  refine ⟨p,E,r,fun z m => (s z m).trans vlow,f,?_,ord,?_⟩
  · intro i
    refine ⟨fun z m => (s z m).trans_le ((inc o).le_iff_le.mp ?_),
      (inc o).lt_iff_lt.mp ((e i).trans_lt (bound i))⟩
    rw [e]; exact self_le_add_right (pos o v) (rank Q i)
  exact fun i _ b j a => reply b (y:=val (f j)) ((ord j i).mpr a)

theorem iff_hosted (o : OrderD) : Hosted Q ↔ Q.otp < cutRank o := by
  letI := o
  letI := Q.wo
  refine ⟨fun b => ?_,hosted o⟩
  obtain ⟨p,_,_,_,f,d,m,_⟩ := b []
  let g : Prior Q ↪r Subrel ((· < ·) : C → C → Prop) (· < p) :=
    RelEmbedding.ofMonotone (fun i => ⟨f i,(d i).2⟩) (fun i j h => (m i j).mpr h)
  have u : Q.otp ≤ pos o p := by
    rw [pos,← type_subrel]
    exact g.ordinal_type_le
  exact u.trans_lt (under o p)

theorem handles (l : Q.otp ≤ limit omegaType) : Handles Q :=
  R5KPriceRanks.handles_iff.mpr fun o => l.trans ((limit_lt o (start o)).trans (mass_lt o)).le

theorem actual (l : Q.otp ≤ limit omegaType) (o : OrderD) : Hosted Q :=
  hosted o (l.trans_lt (limit_lt o (start o)))
end R5KBandsIterate
