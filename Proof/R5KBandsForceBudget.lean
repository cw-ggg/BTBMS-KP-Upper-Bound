import R5KBandsForceValue
set_option autoImplicit false
noncomputable section
namespace R5KBandsForce
open OmegaY.PTO OmegaY.PTO.Gap OmegaY.PTO.Gap.Comp OmegaY.PTO.Gap.Comp.Setup
open R5KWorlds (NumF)
open R5KFairCompile (D OrderD Inc)
open R5KLowerGap (Valuation)
variable {K r m L i j : ℕ} {S : Aux.Signature K r m} {o : OrderD}

structure Board (S : Aux.Signature K r m) (L : ℕ) where
  W : Bands (K+1) (r+5) D
  strong : Strong W
  A : Anchors.Frame D W.p 10
  depth : ∀ i, (S.body i).shape.depth ≤ L
  space : 20 ≤ L

namespace Board
variable (B : Board S L)

def frame : Anchors.Frame D B.W.p 0 where
  anchor z := B.A.anchor (toLex (.inl (Sum.elim id Fin.elim0 (ofLex z))))
  sep := B.A.sep
  mono := by
    intro x y h
    apply B.A.mono
    change Sum.Lex (· < ·) (· < ·) (ofLex x) (ofLex y) at h
    cases h with
    | inl l => exact Sum.Lex.inl l
    | inr => exact Fin.elim0 ‹Fin 0›
    | sep => exact Fin.elim0 ‹Fin 0›
  below _ := B.A.below _
  small := B.A.small

def setup (σ : Valuation) : Setup K r m L D :=
  ⟨B.W,B.strong,B.frame,S,B.depth,B.space,asks σ⟩

abbrev State := World (Prices.width L) D B.A.sep

def upper (i : ℕ) := B.A.anchor (toLex (.inr ⟨min i 9,by omega⟩))
def price (i : ℕ) : Prices.Price K D := toLex (r+4,Anchors.constant K (B.upper i))
def Pay (i : ℕ) (w : B.State) := i ≤ 9 ∧ (B.setup 0).Pay w (B.price i)

theorem rank {i j : ℕ} (l : i < j) (cap : j ≤ 9) : B.price i < B.price j :=
  Prod.Lex.lt_iff.mpr (.inr ⟨rfl,Anchors.constant_strict K
    (B.A.mono (Sum.Lex.inr (show (⟨min i 9,by omega⟩ : Fin 10) < ⟨min j 9,by omega⟩ by
      change min i 9 < min j 9; omega)))⟩)

variable {B} {w u : B.State} {σ : Valuation} {e : ℕ → ℕ} {d : Bool} {a : NumF}

theorem Pay.lower (h : B.Pay i w) (l : j ≤ i) : B.Pay j w := by
  rcases l.eq_or_lt with rfl|lt
  · exact h
  exact ⟨lt.le.trans h.1,h.2.lower (B.rank lt h.1).le
    (fun _ a => Anchors.constant_fits _ ((B.A.below _).trans a.high).le)⟩

theorem Pay.all [WellFoundedLT D] (h : B.Pay i w) (σ : Valuation) (n : ℕ) : (B.setup σ).data.pay n w := by
  have k : (B.setup σ).Pay w (B.price i) := h.2
  exact k.lower (q:=(B.setup σ).ordBudget n) (show (B.setup σ).ordBudget n < B.price i from Prod.Lex.lt_iff.mpr (.inr
    ⟨rfl,Anchors.constant_strict K (B.A.mono (Sum.Lex.sep _ _))⟩)).le
    (fun _ a => (B.setup σ).fixed_fit _ _ a.high)

theorem Pay.replace (h : B.Pay i w) (s : Set ℕ) : B.Pay i { w with tickets := s } := by
  obtain ⟨c,x,m,b⟩ := h
  exact ⟨c,x,⟨⟨m.high,m.whole⟩,m.mem⟩,b⟩

structure Go (B : Board S L) (σ : Valuation) (w u : B.State) (i : ℕ) : Prop where
  move : ∃ f, (B.setup σ).Flow w u f (B.price (i+1))
  loss : ¬(B.setup σ).Win u
  paid : B.Pay i u
  lt : u.b < w.b

theorem Go.take [WellFoundedLT D] (h : B.Go σ w u i) (p : H (B.setup σ) e w d a) : H (B.setup σ) e u d a := by
  obtain ⟨_,g⟩ := h.move
  exact carryHigh p g (show r+2 < r+4 by omega)

theorem play [WellFoundedLT D] (no : ¬(B.setup σ).Win w) (pay : B.Pay (i+1) w)
    (d : Bool) (a : NumF) : ∃ u, B.Go σ w u i ∧
      (H (B.setup σ) e u d a ∨ ¬duty (T:=B.setup σ) e u (H (B.setup σ) e u) d a) := by
  have small : bill (B.setup σ) d a < B.price i :=
    Prod.Lex.lt_iff.mpr (.inl (show r+2 < r+4 by omega))
  obtain ⟨u,f,g,l,p,t,h⟩ := attempt (e:=e) no pay.2 (B.rank (Nat.lt_succ_self i) pay.1)
    small (fun v => Anchors.constant_fits _ ((B.A.below _).trans v.boundary.high).le)
    {B.upper i} (fun _ h => (Finset.mem_singleton.mp h).trans_le (B.A.below _).le)
    (by
      intro v sub j y eq
      have a : B.upper i = y := WithTop.coe_injective eq
      exact sub (Finset.mem_singleton.mpr a.symm)) (by
      intro g fix; unfold relabel price; simp only [ofLex_toLex]; congr 2
      funext j; change WithTop.map g (↑(B.upper i)) = ↑(B.upper i)
      rw [WithTop.map_coe,fix _ (Finset.mem_singleton_self _)])
  exact ⟨u,⟨⟨f,g⟩,l,⟨(Nat.le_succ _).trans pay.1,p⟩,t⟩,h⟩

variable [WellFoundedLT D]

theorem decide (no : ¬(B.setup σ).Win w) (pay : B.Pay (i+1) w) (a : NumF) :
    ∃ u, B.Go σ w u i ∧ (H (B.setup σ) e u false a ∨ H (B.setup σ) e u true a) := by
  obtain ⟨u,h,l|l⟩ := play (e:=e) no pay false a
  · exact ⟨u,h,.inl l⟩
  exact ⟨u,h,.inr (not_not.mp l)⟩

theorem fail (no : ¬(B.setup σ).Win w) (pay : B.Pay (i+1) w) (h : H (B.setup σ) e w false a) :
    ∃ u, B.Go σ w u i ∧ ¬duty (T:=B.setup σ) e u (H (B.setup σ) e u) true a := by
  obtain ⟨u,k,t|t⟩ := play (e:=e) no pay true a
  · exact (conflict k.loss t (k.take h)).elim
  exact ⟨u,k,t⟩

theorem useAll {A : ℕ → NumF} (no : ¬(B.setup σ).Win w) (pay : B.Pay (i+1) w)
    (h : H (B.setup σ) e w true (.all j A)) (x : ℕ) (small : (A x).depth ≤ j) :
    ∃ u, B.Go σ w u i ∧ H (B.setup σ) e u true (A x) := by
  obtain ⟨u,k,t|t⟩ := decide (e:=e) no pay (A x)
  · obtain ⟨_,_,g,_,_,p⟩ := expose k.loss (k.take h)
    exact (p x (carry t g (child _ _ (Nat.lt_succ_of_le small)))).elim
  exact ⟨u,k,t⟩

end Board
end R5KBandsForce
