import R5KBandsIterateTower

set_option autoImplicit false
noncomputable section
namespace R5KBandsIterate
open R5KLowerRestart R5KLowerRestart.FairRun OmegaY.PTO R5KFullRoute Ordinal OneY.PairPTO
open R5KPriceRanks.Moving (C val)
variable {t p E : C} {ξ γ : O}

theorem name (o : OrderD) (l : ξ < cutRank o) : ∃ x, pos o x = ξ := by
  letI := o
  rw [cutRank,← type_subrel] at l
  exact typein_surj ((· < ·) : C → C → Prop) l

theorem Root.lower (o : OrderD) (h : Root t p E) :
    ∀ ξ < pos o p, tower (pos o t) ξ ≤ pos o p := by
  letI := o
  induction t using WellFoundedLT.induction generalizing p E with
  | ind t ih =>
    intro x l
    by_cases b : pos o t = 0
    · rw [b,zero]; exact epsilonAbove_le l (fixed o h.strong 0)
    rw [pos_eq b]
    apply Ordinal.iSup_le
    rintro ⟨γ,lt⟩
    obtain ⟨s,e⟩ := name o (lt.trans (under o t))
    have st := (inc o).lt_iff_lt.mp (e.trans_lt lt)
    have inside (y) (a : y < pos o p) : tower γ y < pos o p := by
      obtain ⟨z,rfl⟩ := name o (a.trans (under o p))
      obtain ⟨u,m,c,d⟩ := h.drop st [z] (by simpa using (inc o).lt_iff_lt.mp a)
      rw [← e]
      exact (ih s st c _ (inc o (d z List.mem_cons_self))).trans_lt (inc o m)
    apply Ordinal.iSup_le
    intro n
    suffices (tower γ)^[n] x < pos o p from this.le
    induction n with
    | zero => exact l
    | succ n ih => rw [Function.iterate_succ_apply']; exact inside _ ih

theorem Root.closed (o : OrderD) (h : Root t p E) (l : ξ < pos o p) (a : γ < pos o t) :
    tower γ ξ < pos o p := ((index ξ) a).trans_le (h.lower o _ l)

theorem Root.starts (o : OrderD) (h : Root p p E) : omegaType < pos o p := by
  have a : Edge 2 (val p) (val E) := by
    have f := Price.rung_fits 2 0
    have l := Route.legal_roll (P:=FairRun.route) (x:=val p) (fun _ => val p) f (R5KLowerGap.between 2).1
      (fun _ _ _ k => (Nat.not_lt_zero _ k).elim) (fun _ k => (Nat.not_lt_zero _ k).elim)
    rw [Route.roll_const f] at l
    exact h.2.lower fair l ⟨0,fun _ _ => (R5KLowerGap.prices (by decide : 2 < 3)).trans_le
      (R5KPriceRanks.Moving.floor 1 _ _)⟩
  exact higher o a

theorem joint (o : OrderD) (ξ : O) (l : ξ < cutRank o) (S : List C) :
    ∃ p E : C, (∀ z ∈ S, z < p) ∧ Root p p E ∧
      (∀ K r, ∃ B : Bands K r C, B.p = p ∧ B.E = E ∧ B.R = Rel r) ∧
      max omegaType ξ < pos o p ∧ pos o p < cutRank o ∧
      ∀ x < pos o p, ∀ θ < pos o p, tower θ x < pos o p := by
  obtain ⟨u,rfl⟩ := name o l
  obtain ⟨p,E,e,k⟩ := supply 5 (u::S)
  have h := root e
  exact ⟨p,E,fun z m => k z (List.mem_cons_of_mem _ m),h,
    fun K r => ⟨make K r p E h.strong,rfl,rfl,rfl⟩,
    max_lt (h.starts o) (inc o (k u List.mem_cons_self)),under o p,fun _ a _ b => h.closed o a b⟩

theorem closed (o : OrderD) (l : ξ < cutRank o) (m : γ < cutRank o) : tower γ ξ < cutRank o := by
  obtain ⟨_,_,_,_,_,w,b,r⟩ := joint o _ (max_lt l m) []
  obtain ⟨e,f⟩ := max_lt_iff.mp (max_lt_iff.mp w).2
  exact (r _ e _ f).trans b

def cross (x : O) := tower x x

def limit (x : O) := ⨆ n : ℕ, cross^[n] x

theorem cross_strict : StrictMono cross := by
  intro x y l
  exact ((index _) l).trans_le (monoArg y l.le)

theorem limit_above (x : O) : cross x < limit x :=
  Ordinal.lt_iSup_iff.mpr ⟨2,growth _ _⟩

theorem limit_lt (o : OrderD) (l : ξ < cutRank o) : limit ξ < cutRank o := by
  obtain ⟨p,_,_,_,_,w,b,r⟩ := joint o _ l []
  refine lt_of_le_of_lt (Ordinal.iSup_le fun n => ?_) b
  suffices cross^[n] ξ < pos o p from this.le
  induction n with
  | zero => exact (max_lt_iff.mp w).2
  | succ n ih => rw [Function.iterate_succ_apply']; exact r _ ih _ ih

theorem start (o : OrderD) : omegaType < cutRank o := by
  obtain ⟨_,_,e,_⟩ := supply 2 []
  exact (higher o e).trans (under o _)

theorem mass_lt (o : OrderD) : cutRank o < mass o := by
  letI := o
  exact typein_lt_type _ graph.a

theorem window (o : OrderD) : Gap.Original.nextLimit omegaType < cross omegaType ∧
    cross omegaType < limit omegaType ∧ limit omegaType < cutRank o ∧ cutRank o < mass o := by
  rw [← OrdinalBridge.level_one,← finite]
  exact ⟨(index _) ((natCast_lt_omega0 1).trans (R5KIndexedHost.omegaLt.trans
    R5KIndexedHost.belowOmega)),limit_above _,limit_lt o (start o),mass_lt o⟩
end R5KBandsIterate
