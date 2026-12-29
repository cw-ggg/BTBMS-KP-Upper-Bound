import R5KVarySeedGraph
set_option autoImplicit false
noncomputable section
namespace R5KVarySeed
open R5KLowerRestart R5KLowerRestart.FairRun R5KLowerRestart.Inner R5KLowerGap BTBMS Ordinal
open R5KFairCompile (D OrderD Inc)
open R5KFairLevels (O)
open R5KFairOverflow.Deep (clear level)

/-- A contribution on every interval ending at the payer. The support can
be any earlier strictly increasing list, the target may even be the last name. -/
structure Credit (o : OrderD) (i : ℕ) (p : Key) (α : O) : Prop where
  bound : ∀ {f : ℕ → X} {x : D} {y : X} {q : Key}, Early i f x.val → Scoped i q → p ≤ q →
    route.Edge x.val y (cost f q) → ∀ z : D, z < x → Inc o z + α ≤ Inc o x

variable {o : OrderD} {i k j n t : ℕ} {p q : Key} {α β : O}

theorem Credit.mono (h : Credit o i p α) (l : p ≤ q) : Credit o i q α :=
  ⟨fun a s k e => h.bound a s (l.trans k) e⟩

theorem unit (o : OrderD) (i : ℕ) (p : Key) : Credit o i p 1 := by
  constructor
  letI := o
  intro f x y q a s l e z zx
  exact Order.succ_le_iff.mpr ((typein_lt_typein _).mpr zx)

theorem Credit.raise (h : Credit o i p α) (pos : 0 < α) (cert : Certificate i p)
    (lo : J 0 ≤ p) (lt : p < q) : Credit o i q (α * omega0) := by
  constructor
  intro f x y r early sr le e z zx
  have finite (n : ℕ) : ∀ u : D, u < x → Inc o u + α * (n : O) ≤ Inc o x := by
    induction n with
    | zero =>
      intro u l
      letI := o
      simpa only [Nat.cast_zero,mul_zero,add_zero] using
        (show Inc o u ≤ Inc o x from ((typein_lt_typein _).mpr l).le)
    | succ n ih =>
      intro u l
      obtain ⟨w,uw,wx,a,b⟩ := fresh early sr e cert lo (lt.trans_le le) (z:=u.val) l
      let v : D := ⟨w,wx.trans x.property⟩
      have gain := h.bound (x:=v) a cert.scope le_rfl b u uw
      rw [R5KFairCompile.castNext,Ordinal.mul_succ]
      rw [show α * (n : O) + α = α + α * (n : O) by
        rw [← Ordinal.mul_succ]
        rw [show Order.succ (n : O) = 1 + (n : O) by rw [← R5KFairCompile.castNext]; norm_cast; omega]
        rw [mul_add,mul_one],← add_assoc]
      exact (add_le_add_left gain _).trans (ih v wx)
  apply le_of_not_gt
  intro low
  obtain ⟨a,l,b⟩ := (((isNormal_add_right (Inc o z)).comp
    (isNormal_mul_right pos)).lt_iff_exists_lt isSuccLimit_omega0).mp low
  obtain ⟨n,rfl⟩ := lt_omega0.mp l
  exact b.not_ge (finite n z zx)

variable {U W : Word} {F : R5KFairOverflow.Forest k}

theorem Growth.real (r : Growth F β) (len : U.length = t+1) (pt : 0 < t)
    (fit : F.fits t t W) (g : History i (U ++ W)) (lo : J 0 ≤ Inner.print i U)
    (h : Credit o i (Inner.print i U) α) (pos : 0 < α) :
    Credit o i (Inner.print i (U ++ W)) (α * omega0 ^ β) := by
  induction r generalizing W with
  | zero => simpa using h.mono (prefix_le i (by omega) W)
  | up s _ ih =>
    obtain ⟨V,R,v,_,a,b⟩ := s len pt le_rfl (clear len) fit g
    have m : 2 ≤ (U ++ V).length := by simp; omega
    have l := lo.trans (prefix_le i (by omega) V)
    have hist := History.drop a m
    have cert : Certificate i (Inner.print i (U ++ V)) := .history hist (scopeKey _ _)
      ((show relKey 0 (price 0 4) ≤ J 0 by decide +kernel).trans l)
    rw [opow_succ,← mul_assoc]
    exact (ih v hist).raise (mul_pos pos (opow_pos _ omega0_pos)) cert l
      ((extend i (by omega) R []).trans_le b)
  | via s _ ih =>
    obtain ⟨V,v,a,b⟩ := s len pt le_rfl (clear len) fit g
    exact (ih v a).mono b
  | @lim _ _ l f cof _ ih =>
    constructor
    intro u x y q early sq le e z zx
    apply le_of_not_gt
    intro low
    have norm := ((isNormal_add_right (Inc o z)).comp (isNormal_mul_right pos)).comp
      (isNormal_opow one_lt_omega0)
    obtain ⟨a,v,b⟩ := (norm.lt_iff_exists_lt l).mp low
    obtain ⟨n,w⟩ := cof a v
    exact (b.trans (norm.strictMono w)).not_ge ((ih n fit g).bound early sq le e z zx)

theorem scaleLine (h : Credit o i (J t) α) (p : 0 < α) (eq : k+1+j = i+4) (n : ℕ) :
    Credit o i (J (t+n)) (α * omega0 ^ level j n) := by
  obtain ⟨W,e,m⟩ := fitLine eq t n
  have g := ladder_history i (t+n)
  have l : J 0 ≤ Inner.print i (ladder i t) := by rw [ladder_key]; exact prices.monotone (Nat.zero_le _)
  rw [← ladder_key i] at h ⊢
  rw [e] at g ⊢
  exact (lineGrowth k j n).real (by simp [ladder]) (Nat.succ_pos t) m g l h p

#print axioms scaleLine
end R5KVarySeed
