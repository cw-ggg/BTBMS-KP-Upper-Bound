import R5KFairOneTestOld
import R5KFairOneTestKeys

/-! 若忽略所有从未成为可用首数的标记，负排除式仍能由原估值反驳。 -/
set_option autoImplicit false
noncomputable section
namespace R5KFairOneTest
open R5KLowerGap R5KWorlds R5KFairCompile R5KFairSpan OmegaY.PTO.Gap Ordinal
open R5KFairLevels (O)
open NumF (excludes least noneLeast)
open scoped Classical
variable {Q : Declared.Order} {i j n : ℕ} {o : OrderD} {ρ : Valuation}

noncomputable def Visible (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (n j : ℕ) :=
  ∃ d : D, (∃ x, x < d.val ∧ Edge n x d.val) ∧ Inc o d < ρ j ∧
    ∀ y, Q.full.lt y j → ρ y ≤ Inc o d

theorem earliest {d : D} (edge : ∃ x, x < d.val ∧ Edge n x d.val) (l : Inc o d < ρ i) :
    ∃ j, rank Q j ≤ rank Q i ∧ Visible o ρ Q n j ∧ Inc o d < ρ j ∧
      ∀ y, Q.full.lt y j → ρ y ≤ Inc o d := by
  letI := Q.full.wo
  obtain ⟨j,m,p⟩ := Q.full.wo.wf.has_min {y | Inc o d < ρ y} ⟨i,l⟩
  have a : ∀ y, Q.full.lt y j → ρ y ≤ Inc o d := fun y h => le_of_not_gt fun g => p y g h
  exact ⟨j,(typein_le_typein _).mpr (p i l),⟨d,edge,m,a⟩,m,a⟩

theorem detect {W : Type} {A : Arena D W} {w : W} {k : ℕ}
    (r : A.Rules (Inc o))
    (paid : ∀ {v}, A.pay (k+3) v → ∃ x, x < (A.endAt v).val ∧ Edge n x (A.endAt v).val)
    (forced : ∀ {v p}, A.losing (Inc o) ρ v → A.tag ρ v false (.test p) → p → False)
    (l : A.losing (Inc o) ρ w) (p : A.pay (k+8) w) (bad : A.tag ρ w true (noneLeast Q))
    {T : ℕ → Prop} (no : A.tag ρ w false (Segment.reject T j)) :
    ∃ y, Q.full.lt y j ∧ Visible o ρ Q n y ∧ ¬T y := by
  obtain ⟨_,a,u,t⟩ := r.splitImp l p no (show 4 ≤ 5 by decide)
  obtain ⟨_,b,v,_⟩ := r.splitImp a.lose a.paid t (show 3 ≤ 5 by decide)
  have z := b.keep (a.keep bad le_rfl) le_rfl
  obtain ⟨_,e,neg|pos⟩ := r.decide (a:=least Q j) b.lose b.paid (show 2 ≤ 5 by decide)
  case inr =>
    obtain ⟨_,c,g⟩ := r.useAll e.lose e.paid (e.keep z le_rfl) j le_rfl (by decide)
    obtain ⟨_,d,h⟩ := r.useImp c.lose c.paid g
      (c.keep (e.keep (b.keep u (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _)) (show 4 ≤ 5 by decide)
    obtain ⟨_,a',q⟩ := r.useImp d.lose d.paid h
      (d.keep (c.keep pos (show 2 ≤ 5 by decide)) (show 2 ≤ 5 by decide)) (show 3 ≤ 5 by decide)
    exact (r.truth a'.lose q).elim
  obtain ⟨_,f,y,yh⟩ := r.splitAll e.lose e.paid neg (show 2 ≤ 5 by decide)
  obtain ⟨_,g',m,s⟩ := r.splitImp f.lose f.paid yh (show 1 ≤ 5 by decide)
  have lt : Q.full.lt y j := not_not.mp (forced g'.lose s)
  obtain ⟨x,bx,vis,hi,_⟩ := earliest (Q:=Q) (paid g'.paid) (g'.lose y (r.member g'.lose m))
  letI := Q.full.wo
  refine ⟨x,(typein_lt_typein _).mp (bx.trans_lt ((typein_lt_typein _).mpr lt)),vis,?_⟩
  have first := g'.keep (f.keep (e.keep v (show 2 ≤ 5 by decide)) (show 2 ≤ 5 by decide)) (show 2 ≤ 5 by decide)
  obtain ⟨_,a',b'⟩ := r.insert g'.lose g'.paid x hi
  obtain ⟨_,c',t'⟩ := r.useAll a'.lose a'.paid (a'.keep first (show 2 ≤ 5 by decide)) x le_rfl (by decide)
  obtain ⟨_,d',u'⟩ := r.accept c'.lose c'.paid (c'.nums b')
  obtain ⟨_,e',s'⟩ := r.useImp d'.lose d'.paid (d'.keep t' (show 1 ≤ 5 by decide)) u' (show 1 ≤ 5 by decide)
  exact r.truth e'.lose s'

/-- 压缩后仍有全部首数。每个位置都由原估值的一个真实付费端点隔开。 -/
structure Packed (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (n i : ℕ) : Prop where
  seen : ∀ j, rank Q j ≤ rank Q i → Visible o ρ Q n j
  upper : ∀ j, rank Q i < rank Q j → ρ j = 0

variable {R : ℕ → Prop}

theorem pack (h : R i) (see : ∀ j, R j → Visible o ρ Q n j)
    (last : ∀ j, R j → rank Q j ≤ rank Q i) :
    ∃ s : Segment Q Q, s.dom = R ∧ rank Q (s.map i) ≤ rank Q i ∧ Packed o (s.vals ρ) Q n (s.map i) := by
  letI := Q.full.wo
  let r := Subrel Q.full.lt R
  have le (j : Subtype R) : typein r j ≤ rank Q j.val := by
    induction j using (inferInstance : IsWellOrder _ r).wf.induction with
    | h j ih =>
      by_contra! l
      obtain ⟨y,e⟩ := typein_surj r (l.trans (typein_lt_type r j))
      have a := (typein_lt_typein r).mp (e.trans_lt l)
      exact ((typein_lt_typein Q.full.lt).mpr (show Q.full.lt y.val j.val from a)).not_ge (e.ge.trans (ih y a))
  have pick (j : ℕ) : ∃ y, ∀ m : R j, rank Q y = typein r ⟨j,m⟩ := by
    by_cases a : R j
    · obtain ⟨y,e⟩ := typein_surj Q.full.lt ((le ⟨j,a⟩).trans_lt (typein_lt_type Q.full.lt j))
      exact ⟨y,fun _ => e⟩
    exact ⟨j,fun m => (a m).elim⟩
  choose f e using pick
  let s : Segment Q Q := ⟨R,f,by
    intro x a y b eq
    exact congrArg Subtype.val ((typein_inj r).mp ((e x a).symm.trans
      ((congrArg (rank Q) eq).trans (e y b)))),by
    intro x y a b l
    apply (typein_lt_typein Q.full.lt).mp
    change rank Q (f x) < rank Q (f y)
    rw [e x a,e y b]; exact (typein_lt_typein r).mpr l⟩
  have pre {x : ℕ} (a : rank Q x ≤ rank Q (s.map i)) : ∃ y, R y ∧ s.map y = x := by
    obtain ⟨y,g⟩ := typein_surj r (a.trans_lt ((e i h).trans_lt (typein_lt_type r _)))
    exact ⟨y,y.property,(typein_inj Q.full.lt).mp ((e y y.property).trans g)⟩
  refine ⟨s,rfl,(e i h).trans_le (le ⟨i,h⟩),?_,?_⟩
  · intro j a
    obtain ⟨y,m,rfl⟩ := pre a
    obtain ⟨d,p,l,g⟩ := see y m
    refine ⟨d,p,by rwa [s.val_eq m],?_⟩
    intro z b
    obtain ⟨x,t,rfl⟩ := pre (((typein_lt_typein _).mpr b).le.trans a)
    rw [s.val_eq t]
    apply g
    have k : rank Q (f x) < rank Q (f y) := (typein_lt_typein _).mpr b
    rw [e x t,e y m] at k
    exact (typein_lt_typein r).mp k
  intro j a
  rw [Segment.vals,dif_neg]
  rintro ⟨x,m,rfl⟩
  exact a.not_ge ((typein_le_typein Q.full.lt).mpr (fun l =>
    ((typein_le_typein Q.full.lt).mp (last x m)) ((typein_lt_typein r).mp
      ((e i h).symm.trans_lt (((typein_lt_typein _).mpr l).trans_eq (e x m))))))

#print axioms pack
#print axioms detect
end R5KFairOneTest
