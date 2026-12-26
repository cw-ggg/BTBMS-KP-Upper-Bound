import R5TRSplitRows
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRSplit
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} {A : Axis M}
  {X : Type} {Γ : Ctx M X}

/-- Finite prefix prices. Each block begins with open-column, host,
then open-height or end-slot, then the next raw symbol. -/
noncomputable def prices (G : Ground M) (A : Axis M) : ℕ → Axis M
  | 0 => point G
  | n+1 => product G A (prices G A n)

noncomputable def initial (G : Ground M) (w : M.R) (i : M.N) : ℕ → M.R
  | 0 => G.numeral G.zero
  | n+1 => G.pair (G.col w i) (initial G w (G.succ i) n)

theorem pricesPaid (w : HasW G) (a : Paid A) (n : ℕ) : Paid (prices G A n) := by
  induction n with
  | zero => exact pointPaid G
  | succ n ih => exact productPaid G _ _ w a ih

theorem initialLow {w : X → M.R} (h : Real Γ w) (i : M.N) (n : ℕ) :
    Real Γ (fun j => initial G (w j) i n) := by
  induction n generalizing i with
  | zero => exact Real.const _
  | succ n ih => exact (G.col_def h (Local.Num.const i)).pair G (ih _)

theorem priced {w : M.R} (h : ∀ i, A.has (G.col w i)) (i : M.N) (n : ℕ) :
    (prices G A n).has (initial G w i n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact ⟨_,_,rfl,h _,ih _⟩

theorem monotone {u v : M.R} {k : M.N} (diff : Words.wins G A u v k) (n : ℕ) :
    let P := prices G A n
    P.lt (initial G u G.zero n) (initial G v G.zero n) ∨
      initial G u G.zero n = initial G v G.zero n := by
  suffices ∀ i, ¬M.pred lessIndex k i → (prices G A n).lt (initial G u i n) (initial G v i n) ∨
      initial G u i n = initial G v i n from this _ (G.ar.zero _)
  induction n with
  | zero => exact fun _ _ => .inr rfl
  | succ n ih =>
    intro i l
    rcases Words.triN G i k with e|rfl|e
    · rcases ih (G.succ i) ((G.ar.succ i k).mpr e) with z|z
      · exact .inl ⟨_,_,_,_,rfl,rfl,.inr ⟨diff.1 _ e,z⟩⟩
      exact .inr (by rw [initial,initial,diff.1 _ e,z])
    · exact .inl ⟨_,_,_,_,rfl,rfl,.inl diff.2⟩
    exact (l e).elim

/-- Only realized keys are included. The last argument is the actual
relation from key to (possibly nonunique) record. -/
def alphabet (G : Ground M) (A : Axis M) (E : M.F) : Axis M where
  has x := (∀ i, A.has (G.col x i)) ∧ ∃ t, G.edge E x t
  lt x y := ∃ i, Words.wins G A x y i

variable (G A) (E : M.F)

theorem defined (a : Paid A) : (alphabet G A E).Defined := by
  refine ⟨?_,(Words.defined G A (stop G) a.low).lt⟩
  intro X Γ x h
  exact (allN fun _ k _ t => (G.col_def (real (k.real h)) (num t)).unary a.low.has).and
    (exR fun _ k _ t => G.edge_def (Term.const _) (k.real h) t)

theorem linear (a : Paid A) : Linear M (alphabet G A E).has (alphabet G A E).lt := by
  constructor
  · rintro u b ⟨i,_,p⟩
    exact a.order.irrefl _ (b.1 i) p
  · rintro u v w b c d ⟨i,s,p⟩ ⟨j,t,q⟩
    rcases Words.triN G i j with l|rfl|l
    · exact ⟨i,fun k m => (s k m).trans (t k (G.ar.linear.trans _ _ _ m l)),by rwa [←t i l]⟩
    · exact ⟨i,fun k m => (s k m).trans (t k m),a.order.trans _ _ _ (b.1 i) (c.1 i) (d.1 i) p q⟩
    exact ⟨j,fun k m => (s k (G.ar.linear.trans _ _ _ m l)).trans (t k m),by rwa [s j l]⟩
  intro u v b c
  by_cases e : u = v
  · exact .inr (.inl e)
  obtain ⟨i,s,p⟩ := Words.first G e
  rcases a.order.tri _ _ (b.1 i) (c.1 i) with l|l|l
  · exact .inl ⟨i,s,l⟩
  · exact (p l).elim
  exact .inr (.inr ⟨i,fun j m => (s j m).symm,l⟩)

def price (x : M.R) := initial G x G.zero 4

def Recorded (x z : M.R) := ∃ t, G.edge E x t ∧ G.pair (price G x) t = z

theorem recordLow : Binary (M:=M) (Recorded G E) := by
  intro X Γ x z h u
  refine exR ?_
  intro _ _ _ k _ e
  exact (G.edge_def (Term.const _) (k.real h) e).and
    (((initialLow (real (k.real h)) G.zero 4).pair G (real e)).eq (real (k.real u)))

def letters (a : Paid A) (w : HasW G) : Letters G where
  alphabet := alphabet G A E
  defined := defined G A E a
  linear := linear G A E a
  classes := prices G A 4
  paid := pricesPaid w a 4
  records := (binary_family G (recordLow G E)).choose
  cover := by
    rintro x ⟨h,t,e⟩
    exact ⟨_,t,priced h G.zero 4,((binary_family G (recordLow G E)).choose_spec _ _).mpr ⟨_,e,rfl⟩⟩
  monotone := by
    rintro x y p q t u _ _ h k ⟨_,d⟩
    obtain ⟨_,_,e⟩ := ((binary_family G (recordLow G E)).choose_spec _ _).mp h
    obtain ⟨_,_,r⟩ := ((binary_family G (recordLow G E)).choose_spec _ _).mp k
    rw [←(G.pair_eq e).1,←(G.pair_eq r).1]
    exact monotone d 4

theorem rep (a : Paid A) (w : HasW G) (x b t : M.R) :
    (letters G A E a w).Rep x b t ↔ (∀ i, A.has (G.col x i)) ∧ price G x = b ∧ G.edge E x t := by
  constructor
  · rintro ⟨h,e⟩
    obtain ⟨_,v,r⟩ := ((binary_family G (recordLow G E)).choose_spec _ _).mp e
    obtain ⟨z,rfl⟩ := G.pair_eq r
    exact ⟨h.1,z,v⟩
  rintro ⟨h,rfl,e⟩
  exact ⟨⟨h,_,e⟩,((binary_family G (recordLow G E)).choose_spec _ _).mpr ⟨_,e,rfl⟩⟩
end
end R5TRSplit
