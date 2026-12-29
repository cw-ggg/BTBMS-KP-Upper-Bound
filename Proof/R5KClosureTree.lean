import R5KZeroGuard

/-! KB descent trees with arbitrarily large copies of each next letter. -/
set_option autoImplicit false
namespace R5KClosure
open OneY.PairPTO OneY.PairPTO.ACA Geo Ordinal
open scoped Ordinal

variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}

theorem kb_induction (R : RawModel W) {p : N → Prop} {L : N → N → Prop}
    (ad : Ad R.M p) (step : ∀ x, p x → ∀ i, R.S i < Raw.len R x →
      L (R.left (Raw.digit R x (R.S i))) (R.left (Raw.digit R x i)))
    (h : TI R.M L) : TI R.M (GuardKB.Lt p (Raw.len R) (Raw.digit R)) := by
  apply GuardKB.of_noPath ad (Raw.len_fn R) (fun a b => Raw.digit_fn R a b)
  rintro ⟨g,dg,f⟩
  have left : Fn R.M R.left := by rw [R.fl];exact R.M.left_fn
  apply h.wo
  refine ⟨_,left.comp dg,fun i => ?_⟩
  obtain ⟨x,v,l,e⟩ := f (R.M.S (R.M.S i))
  have a := R.M.lt_next (R.M.S i)
  have b := step x v i (by rw [R.s];exact a.trans_le l)
  rw [R.s,e _ a,e _ ((R.M.lt_next _).trans a)] at b
  exact b

abbrev len := Raw.len RawModel.standardModel
abbrev digit := Raw.digit RawModel.standardModel
abbrev lab (x : ℕ) := x.unpair.1
abbrev Rel := ℕ → ℕ → Prop

def valid (E : Rel) (x : ℕ) := ∀ i, i+1 < len x → E (digit x (i+1)) (digit x i)
abbrev tree (E : Rel) := GuardKB.Lt (valid E) len digit

variable {L E : Rel}

set_option maxHeartbeats 900000 in
theorem tree_wo (l : IsWellOrder ℕ L) (step : ∀ a b, E a b → L (lab a) (lab b)) :
    IsWellOrder ℕ (tree E) := by
  have h : TI RawModel.standardModel.M L := fun _ _ f x => l.wf.induction x f
  have s : ∀ x, valid E x → ∀ i, RawModel.standardModel.S i < len x →
      L (RawModel.standardModel.left (digit x (RawModel.standardModel.S i)))
        (RawModel.standardModel.left (digit x i)) := by
    rw [show RawModel.standardModel.S = (fun i : ℕ => i+1) from rfl,
      show RawModel.standardModel.left = lab from rfl]
    exact fun x v i b => step _ _ (v i b)
  have a : TI RawModel.standardModel.M (tree E) := kb_induction RawModel.standardModel (p:=valid E) (L:=L) trivial s h
  letI : IsStrictTotalOrder ℕ (tree E) := GuardKB.strict (valid E) len digit
  exact {wf := ⟨a (Acc (tree E)) trivial Acc.intro⟩}

def Ext (x y : ℕ) := len x ≤ len y ∧ ∀ i, i < len x → digit y i = digit x i

theorem append {x a : ℕ} (v : valid E x) (de : ∀ i, len x = i+1 → E a (digit x i)) :
    ∃ y, Ext x y ∧ len y = len x + 1 ∧ digit y (len x) = a ∧ valid E y := by
  let R := RawModel.standardModel
  obtain ⟨d,h,t⟩ := R.M.append (R.right x) (len x) a
  let y := R.pair (len x+1) d
  have e : len y = len x+1 := R.left_pair _ _
  have b (i) : digit y i = R.M.atIndex d i := by
    change R.lookup (R.pair (R.right (R.pair (len x+1) d)) i) = _
    rw [R.right_pair,R.get]
  have p : Ext x y := ⟨by omega,fun i hi => (b i).trans ((t i hi).trans (R.get _ _).symm)⟩
  have u := (b _).trans h
  refine ⟨y,p,e,u,?_⟩
  intro i hi
  rcases lt_or_eq_of_le (show i+1 ≤ len x by omega) with f|f
  · rw [p.2 _ f,p.2 _ (by omega)];exact v i f
  rw [f,u,p.2 _ (by omega)]
  exact de _ f.symm

variable [IsWellOrder ℕ L] [IsWellOrder ℕ (tree E)]

def below (L E : Rel) [IsWellOrder ℕ L] (x : ℕ) (α : Ordinal.{0}) :=
  ∀ a, typein L a < α → ∀ m : ℕ, ∃ d, m < d ∧ lab d = a ∧
    ∀ i, len x = i+1 → E d (digit x i)

/-- An ordinal floor for a cone increases by ω^α at its root. -/
theorem room (copies : ∀ a b, L a (lab b) → ∀ m, ∃ d, m < d ∧ lab d = a ∧ E d b)
    (α : Ordinal.{0}) (cap : α ≤ type L) (x : ℕ) (v : valid E x) (h : below L E x α)
    (β : Ordinal.{0}) (floor : ∀ y, valid E y → Ext x y → β ≤ typein (tree E) y) :
    β + ω ^ α ≤ Order.succ (typein (tree E) x) := by
  induction α using WellFoundedLT.induction generalizing x β with
  | ind α ih =>
    by_cases z : α = 0
    · rw [z,opow_zero,← Order.succ_eq_add_one]
      exact Order.succ_le_succ (floor x v ⟨le_rfl,fun _ _ => rfl⟩)
    apply (Ordinal.add_le_iff (opow_ne_zero _ omega0_ne_zero)).mpr
    intro o l
    obtain ⟨γ,g,n,u⟩ := (lt_omega0_opow z).mp l
    obtain ⟨a,rfl⟩ := typein_surj L (g.trans_le cap)
    have many (j : ℕ) : ∃ m : ℕ, ∀ y, valid E y → Ext x y → len x < len y →
        m < digit y (len x) → β + ω ^ typein L a * (j : Ordinal) ≤ typein (tree E) y := by
      induction j with
      | zero => exact ⟨0,fun y vy t _ _ => by simpa using floor y vy t⟩
      | succ j prev =>
        obtain ⟨m,q⟩ := prev
        obtain ⟨d,md,da,de⟩ := h a g m
        obtain ⟨w,wx,wl,wd,vw⟩ := append v de
        have hw : below L E w (typein L a) := by
          intro b ba r
          obtain ⟨c,rc,cb,cd⟩ := copies b d (by rw [da];exact (typein_lt_typein L).mp ba) r
          refine ⟨c,rc,cb,fun i ei => ?_⟩
          rw [show i = len x by omega,wd];exact cd
        have f := ih _ g (typein_lt_type _ _).le w vw hw (β + ω ^ typein L a * (j : Ordinal)) (by
          intro y vy wy
          have ly := wy.1
          exact q y vy ⟨wx.1.trans ly,fun i hi =>
            (wy.2 _ (hi.trans_le wx.1)).trans (wx.2 _ hi)⟩ (by omega)
            (by rw [wy.2 _ (by omega),wd];exact md))
        refine ⟨d,fun y vy xy ly dy => ?_⟩
        rw [Nat.cast_succ,mul_add_one,← add_assoc]
        exact f.trans (Order.succ_le_iff.mpr ((typein_lt_typein _).mpr
          (.inr ⟨vw,vy,.inl ⟨len x,by omega,ly,fun i hi =>
            (wx.2 i hi).trans (xy.2 i hi).symm,wd.trans_lt dy⟩⟩)))
    obtain ⟨m,q⟩ := many n
    obtain ⟨d,md,_,de⟩ := h a g m
    obtain ⟨w,wx,wl,wd,vw⟩ := append v de
    have lt : tree E w x := .inr ⟨vw,v,.inr ⟨wx.2,.inl (by omega)⟩⟩
    exact (add_lt_add_right u _).trans_le ((q w vw wx (by omega) (by rwa [wd])).trans
      (((typein_lt_typein _).mpr lt).le.trans (Order.le_succ _)))

/-- Both 0 and 1 code the empty word. Their tied digits are ordered by code,
so the order has a point strictly above the ordinal estimate for code 0. -/
theorem power (copies : ∀ a b, L a (lab b) → ∀ m, ∃ d, m < d ∧ lab d = a ∧ E d b) :
    ω ^ type L < type (tree E) := by
  have z : len 0 = 0 := rfl
  have p : below L E 0 (type L) := by
    intro a _ m
    exact ⟨Nat.pair a (m+1),Nat.lt_of_succ_le (Nat.right_le_pair _ _),by simp [lab],
      fun _ e => False.elim (by omega)⟩
  have h := room copies _ le_rfl 0 (by intro i l;omega) p 0 (fun _ _ _ => bot_le)
  rw [zero_add] at h
  have w : len 1 = 0 := rfl
  have l : tree E 0 1 := .inr ⟨by intro i b;omega,by intro i b;omega,
    .inr ⟨fun _ b => False.elim (by omega),.inr ⟨z.trans w.symm,by decide⟩⟩⟩
  exact h.trans_lt ((Order.succ_le_iff.mpr ((typein_lt_typein _).mpr l)).trans_lt (typein_lt_type _ _))

end R5KClosure
