import R5TranslateSortsModel

/-! 仅在确有语义规格的号上读取原子。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateSorts
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy.ThreeSort
open R5TranslateSymbols (Reserved)
open GapStudy.GapNext.Weak.Syntax (ex alt packed)
open GapStudy.GapNext.Strong.Syntax (pair)
open GapStudy.RealClock.Syntax (edge clock order minimum)

inductive Known : ℕ → Prop where
  | small {k} : k < 5 → Known k
  | large {k} : Reserved k → Known (5+k)

noncomputable def Safe : Formula → Prop
  | .eq _ _ => True
  | .rel k _ _ => Known k
  | .neg p | .ex _ p => Safe p
  | .and p q => Safe p ∧ Safe q
  | _ => False

noncomputable def Basic : Low → Prop
  | .rel k _ _ => Reserved k
  | .neg p | .all _ p => Basic p
  | .and p q => Basic p ∧ Basic q
  | _ => True

noncomputable def CoreForm : Full → Prop
  | .low p => Basic p
  | .neg p | .all _ p | .allF p => CoreForm p
  | .and p q => CoreForm p ∧ CoreForm q

theorem kind (k : Kind) : Known (Tagged.KindIndex k) := by
  apply Known.small
  cases k <;> decide

theorem safe_low {p : Low} (h : Basic p) (s : Tagged.Slots) : Safe (Tagged.lowCode p s) := by
  induction p generalizing s with
  | eq => exact trivial
  | rel => exact Known.large h
  | mem | elem => apply Known.small; decide
  | and _ _ ih jh => exact ⟨ih h.1 s,jh h.2 s⟩
  | neg _ ih => exact ih h s
  | all k _ ih => exact ⟨kind k,ih h _⟩

theorem safe_code {p : Full} (h : CoreForm p) (s : Tagged.Slots) : Safe (Tagged.code p s) := by
  induction p generalizing s with
  | low => exact safe_low h s
  | and _ _ ih jh => exact ⟨ih h.1 s,jh h.2 s⟩
  | neg _ ih => exact ih h s
  | all k _ ih => exact ⟨kind k,ih h _⟩
  | allF _ ih => exact ⟨Known.small (by decide),ih h _⟩

theorem safe_guards (s : Tagged.Slots) (n : ℕ) : Safe (Tagged.guards s n) := by
  induction n with
  | zero => exact trivial
  | succ n ih => exact ⟨ih,Known.small (by decide),Known.small (by decide),Known.small (by decide)⟩

theorem safe_shape {p : Formula} (s : R5UpperChecker.shape p) : Safe p := by
  rcases s with rfl|rfl|rfl|rfl|rfl <;>
    simp only [Tagged.extAx,Tagged.tag,Formula.imp,Formula.all,Safe] <;>
    repeat' first | exact trivial | apply Known.small; decide | constructor

theorem safe_conclusion : CoreForm conclusion := by
  have fst : Reserved Raw.fstIndex := .inl rfl
  have snd : Reserved Raw.sndIndex := .inr (.inl rfl)
  have edge' (e i j : ℕ) : Basic (edge e i j) := by
    simp only [edge,pair,packed,Low.iff,Low.imp,ex,alt,Basic,fst,snd,and_self]
  simp only [conclusion,Full.exF,clock,order,minimum,CoreForm,Basic,Low.imp,Low.realEq,
    Low.iff,alt,edge',ex,and_self]
end R5TranslateSorts
