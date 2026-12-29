import R5KFairOneTestPrice

/-! 相邻档。在五次付费以后按原估值读出真实首数，并保留指定余款。 -/
set_option autoImplicit false
noncomputable section
namespace R5KCritical
open R5KWorlds R5KLowerGap R5KFairCompile R5KFairSpan
open OmegaY.PTO.Gap Ordinal NumF
open R5KFairLevels (O)
variable {Q : Declared.Order} {i j : ℕ} {o : OrderD} {ρ : Valuation}
  {W : Type} {A : Arena D W} {R : W → ℕ → Prop} {w : W}

/-- 每次拆负式或作决定后保留旁条件 `R`。 -/
structure Probe (A : Arena D W) (o : OrderD) (ρ : Valuation) (R : W → ℕ → Prop) : Prop where
  play : A.Rules (Inc o)
  truth : ∀ {v p}, A.losing (Inc o) ρ v → A.tag ρ v false (.test p) → p → False
  imp : ∀ {v k a b}, R v (k+1) → A.tag ρ v false (.imp a b) → (imp a b).depth ≤ 5 →
    ∃ u, A.Next (Inc o) ρ v u 3 ∧ R u k ∧ A.tag ρ u true a ∧ A.tag ρ u false b
  all : ∀ {v k n a}, R v (k+1) → A.tag ρ v false (.all n a) → n+1 ≤ 5 →
    ∃ u, A.Next (Inc o) ρ v u 3 ∧ R u k ∧ ∃ y, A.tag ρ u false (a y)
  decide : ∀ {v k} {a : NumF}, R v (k+1) → a.depth ≤ 5 →
    ∃ u, A.Next (Inc o) ρ v u 3 ∧ R u k ∧ (A.tag ρ u false a ∨ A.tag ρ u true a)

def First (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (d : D) (y : ℕ) :=
  Inc o d < ρ y ∧ ∀ z, Q.full.lt z y → ρ z ≤ Inc o d

/-- 改编自 OneTest.detect，首数所在的整份后继连同余款一并返回。 -/
theorem probe (r : Probe A o ρ R) (base : R w 5) (bad : A.tag ρ w true (noneLeast Q))
    {T : ℕ → Prop} (no : A.tag ρ w false (Segment.reject T j)) :
    ∃ v y, R v 0 ∧ First o ρ Q (A.endAt v) y ∧ Q.full.lt y j ∧ ¬T y ∧ A.tag ρ v true (Segment.first T) := by
  obtain ⟨_,a,ra,u,t⟩ := r.imp base no (show 4 ≤ 5 by decide)
  obtain ⟨_,b,rb,v,_⟩ := r.imp ra t (show 3 ≤ 5 by decide)
  have z := b.keep (a.keep bad le_rfl) le_rfl
  obtain ⟨_,e,re,neg|pos⟩ := r.decide (a:=least Q j) rb (show 2 ≤ 5 by decide)
  case inr =>
    obtain ⟨_,c,g⟩ := r.play.useAll e.lose e.paid (e.keep z le_rfl) j le_rfl (by decide)
    obtain ⟨_,d,h⟩ := r.play.useImp c.lose c.paid g
      (c.keep (e.keep (b.keep u (Nat.zero_le _)) (Nat.zero_le _)) (Nat.zero_le _)) (show 4 ≤ 5 by decide)
    obtain ⟨_,a',q⟩ := r.play.useImp d.lose d.paid h
      (d.keep (c.keep pos (show 2 ≤ 5 by decide)) (show 2 ≤ 5 by decide)) (show 3 ≤ 5 by decide)
    exact (r.play.truth a'.lose q).elim
  obtain ⟨_,f,rf,y,yh⟩ := r.all re neg (show 2 ≤ 5 by decide)
  obtain ⟨w',g',rg,m,s⟩ := r.imp rf yh (show 1 ≤ 5 by decide)
  have lt : Q.full.lt y j := not_not.mp (r.truth g'.lose s)
  letI := Q.full.wo
  have l := g'.lose y (r.play.member g'.lose m)
  obtain ⟨x,hi,lo⟩ := Q.full.wo.wf.has_min {a | Inc o (A.endAt w') < ρ a} ⟨y,l⟩
  have bx : rank Q x ≤ rank Q y := (typein_le_typein _).mpr (lo y l)
  have first := g'.keep (f.keep (e.keep v (show 2 ≤ 5 by decide)) (show 2 ≤ 5 by decide)) (show 2 ≤ 5 by decide)
  refine ⟨w',x,rg,⟨hi,fun a t => le_of_not_gt fun u => lo a u t⟩,
    (typein_lt_typein _).mp (bx.trans_lt ((typein_lt_typein _).mpr lt)),?_,first⟩
  obtain ⟨_,a',b'⟩ := r.play.insert g'.lose g'.paid x hi
  obtain ⟨_,c',t'⟩ := r.play.useAll a'.lose a'.paid (a'.keep first (show 2 ≤ 5 by decide)) x le_rfl (by decide)
  obtain ⟨_,d',u'⟩ := r.play.accept c'.lose c'.paid (c'.nums b')
  obtain ⟨_,e',s'⟩ := r.play.useImp d'.lose d'.paid (d'.keep t' (show 1 ≤ 5 by decide)) u' (show 1 ≤ 5 by decide)
  exact r.play.truth e'.lose s'

/-- 在给定序型的整个严格初段上有递增抽样。 -/
def Spread (Q : Declared.Order) (i : ℕ) (α : O) (P : ℕ → Prop) :=
  ∃ f : Set.Iio α → ℕ, StrictMono (rank Q ∘ f) ∧
    ∀ b, b.val ≤ rank Q (f b) ∧ Q.full.lt (f b) i ∧ P (f b)

theorem spread {P : ℕ → Prop} {α : O}
    (h : ∀ s : Segment Q Q, s.dom i → (∀ y, s.dom y → rank Q y ≤ rank Q i) →
      (∀ y, Q.full.lt y i → P y → s.dom y) → α ≤ rank Q (s.map i)) : Spread Q i α P := by
  letI := Q.full.wo
  let T := fun y => y = i ∨ (Q.full.lt y i ∧ P y)
  let r := Subrel Q.full.lt T
  have le (j : Subtype T) : typein r j ≤ rank Q j.val := by
    induction j using (inferInstance : IsWellOrder _ r).wf.induction with
    | h j ih =>
      by_contra! l
      obtain ⟨y,e⟩ := typein_surj r (l.trans (typein_lt_type r j))
      have a := (typein_lt_typein r).mp (e.trans_lt l)
      exact ((typein_lt_typein Q.full.lt).mpr (show Q.full.lt y.val j.val from a)).not_ge (e.ge.trans (ih y a))
  have pick (j : ℕ) : ∃ y, ∀ m : T j, rank Q y = typein r ⟨j,m⟩ := by
    by_cases a : T j
    · obtain ⟨y,e⟩ := typein_surj Q.full.lt ((le ⟨j,a⟩).trans_lt (typein_lt_type Q.full.lt j))
      exact ⟨y,fun _ => e⟩
    exact ⟨j,fun m => (a m).elim⟩
  choose f e using pick
  let s : Segment Q Q := ⟨T,f,by
    intro x a y b eq
    exact congrArg Subtype.val ((typein_inj r).mp ((e x a).symm.trans
      ((congrArg (rank Q) eq).trans (e y b)))),by
    intro x y a b l
    apply (typein_lt_typein Q.full.lt).mp
    change rank Q (f x) < rank Q (f y)
    rw [e x a,e y b]; exact (typein_lt_typein r).mpr l⟩
  have ti : T i := .inl rfl
  have low : α ≤ typein r ⟨i,ti⟩ := by
    refine le_trans (h s ti ?_ (fun y l p => .inr ⟨l,p⟩)) (e i ti).le
    rintro y (rfl|⟨k,_⟩)
    · exact le_rfl
    exact ((typein_lt_typein Q.full.lt).mpr k).le
  choose g eq using fun b : Set.Iio α => typein_surj r ((b.property.trans_le low).trans (typein_lt_type r _))
  refine ⟨fun b => (g b).val,fun a b l => (typein_lt_typein Q.full.lt).mpr
    (show r (g a) (g b) from (typein_lt_typein r).mp ((eq a).trans_lt (lt_of_lt_of_eq l (eq b).symm))),?_⟩
  intro b
  have lt : Q.full.lt (g b).val i := (typein_lt_typein r).mp ((eq b).trans_lt (b.property.trans_le low))
  have ne : (g b).val ≠ i := fun e' => Q.full.wo.wf.irrefl.irrefl i (e' ▸ lt)
  exact ⟨(eq b).ge.trans (le _),lt,((g b).property.resolve_left ne).2⟩
end R5KCritical
