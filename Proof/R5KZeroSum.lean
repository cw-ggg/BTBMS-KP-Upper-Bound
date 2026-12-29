import R5KZeroStage

/-! A single no-search presentation of the whole weak-magma order type. -/
set_option autoImplicit false
namespace R5KZero
open OmegaY.PTO OneY.PairPTO OneY.PairPTO.Calibration Ordinal
noncomputable section

def sum (x y : ℕ) := x.unpair.1 < y.unpair.1 ∨
  x.unpair.1 = y.unpair.1 ∧ Fair.Lt x.unpair.1 0 x.unpair.2 y.unpair.2

theorem sum_pr : PrimrecRel sum := by
  have a := Primrec.unpair.comp (Primrec.fst : Primrec (fun z : ℕ × ℕ => z.1))
  have d := Primrec.unpair.comp (Primrec.snd : Primrec (fun z : ℕ × ℕ => z.2))
  have x := Primrec.fst.comp a
  have y := Primrec.fst.comp d
  exact (Primrec.nat_lt.comp x y).or ((Primrec.eq.comp x y).and
    (order_pr x (Primrec.snd.comp a) (Primrec.snd.comp d)))

def atKey (k i : ℕ) := b k + typein (Fair.Lt k 0) i
def value (x : ℕ) := atKey x.unpair.1 x.unpair.2

theorem before_next (x : ℕ) : value x < b (x.unpair.1 + 1) := by
  have p := isPrincipal_add_omega0_opow (scale x.unpair.1)
  rw [Fair.scale_fixed,Final.scale_eq seven] at p
  exact p (b_strict (Nat.lt_succ_self _))
    ((typein_lt_type _ _).trans (fixed_fair_lt _ _))

theorem increasing {x y : ℕ} (h : sum x y) : value x < value y := by
  rcases h with l|⟨e,p⟩
  · exact (before_next x).trans_le ((b_strict.monotone l).trans le_self_add)
  · rw [value,value,← e,atKey,atKey]
    exact add_lt_add_right ((typein_lt_typein _).mpr p) _

instance ordered : IsWellOrder ℕ sum where
  wf := Subrelation.wf (fun h => increasing h) (InvImage.wf value wellFounded_lt)
  trichotomous x y a d := by
    have e : x.unpair.1 = y.unpair.1 :=
      Nat.le_antisymm (Nat.le_of_not_gt fun l => d (.inl l))
        (Nat.le_of_not_gt fun l => a (.inl l))
    have f : x.unpair.2 = y.unpair.2 := by
      rcases Fair.lt_total x.unpair.1 0 x.unpair.2 y.unpair.2 with h|h|h
      · exact (a (.inr ⟨e,h⟩)).elim
      · exact h
      · exact (d (.inr ⟨e.symm,e ▸ h⟩)).elim
    simpa using congrArg (fun t : ℕ × ℕ => Nat.pair t.1 t.2)
      (show x.unpair = y.unpair from Prod.ext e f)

def block (k : ℕ) : Fair.Lt k 0 ↪r sum where
  toFun := Nat.pair k
  inj' := by intro x y h; simpa using congrArg Nat.unpair h
  map_rel_iff' := by
    intro x y
    change sum (Nat.pair k x) (Nat.pair k y) ↔ _
    simp [sum]

theorem cofinal (k : ℕ) : b (k+1) ≤ type (Fair.Lt (k+1) 0) := by
  apply (fixed_fair_lub k).2
  rintro _ ⟨r,rfl⟩
  change type (Fair.Lt k r) ≤ _
  rw [Fair.type_eq_mu,Fair.type_eq_mu]
  exact mu_arity k _

theorem sum_exact : type sum = omegaType := by
  apply le_antisymm
  · have rank (x : ℕ) : typein sum x ≤ value x := by
      induction x using ordered.wf.induction with
      | h x ih =>
        apply le_of_forall_lt
        intro a l
        obtain ⟨y,rfl⟩ := typein_surj _ (l.trans (typein_lt_type _ _))
        have q := (typein_lt_typein _).mp l
        exact (ih y q).trans_lt (increasing q)
    apply le_of_forall_lt
    intro a l
    obtain ⟨x,rfl⟩ := typein_surj _ l
    exact (rank x).trans_lt ((before_next x).trans (rho_lt _))
  · apply (seeds_cofinal 1).2
    rintro _ ⟨k,rfl⟩
    exact (cofinal k).trans (block _).ordinal_type_le

def whole : Presentation := Presentation.family (fun _ => sum)
  (sum_pr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  (fun _ => ordered) 0

theorem primitive : NoSearch whole.index := Presentation.family_noSearch _ _ _ _

theorem exact_type : whole.otp = omegaType := sum_exact

#print axioms exact_type
#print axioms primitive
end
end R5KZero
