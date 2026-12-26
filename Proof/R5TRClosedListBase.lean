import R5TRClosedBody
set_option autoImplicit false
namespace R5TRClosedList
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRAlignment R5TRRegistration
open R5TRClosed R5WCode Encodable Denumerable
open R5TRLastWord (trunk)
noncomputable section
section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (R : RawModel P)

abbrev len (x a : N) := R5TRSplit.count R a (trunk R x a)
abbrev offset (x a i : N) := R5TRSplit.leftEnd R a (trunk R x a) i
/-- Includes the actual child root. Only the mother's number is subtracted. -/
abbrev raw (x a i : N) := program pr_norm R (R.pair (program pr_number R a)
  (R5TRSplit.piece R a (trunk R x a) i))
end

variable {M : Model} {G : Ground M} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R) (q : M.R)

def Used (s a : M.N) := Closed f s a ∧ ∃ j, G.col q j = record G s a

def Live (s a i : M.N) := Used f q s a ∧ i < len R (f.p.stateAt s) a

/-- Only compare two child keys at matching relative root positions. -/
structure Keys (L : Axis M) (D : M.N → M.N → M.N → M.R) : Prop where
  low : ∀ {X : Type} {Γ : Ctx M X} {s a i : X → M.N}, Local.Num Γ s → Local.Num Γ a →
    Local.Num Γ i → Real Γ (fun j => D (s j) (a j) (i j))
  mem : ∀ {s a i}, Live f q s a i → L.has (D s a i)
  weak : ∀ {s a i}, Live f q s a (R.S i) → ¬ L.lt (D s a i) (D s a (R.S i))
  aligned : ∀ {s a t b i}, Live f q s a i → Live f q t b i →
    offset R (f.p.stateAt s) a i = offset R (f.p.stateAt t) b i →
    (raw R (f.p.stateAt s) a i = raw R (f.p.stateAt t) b i → D s a i = D t b i) ∧
    (Before R (raw R (f.p.stateAt s) a i) (raw R (f.p.stateAt t) b i) → L.lt (D s a i) (D t b i))
end
end R5TRClosedList
