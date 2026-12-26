import R5TRBooksNames
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRBooks
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate R5WCode R5TRFibres
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) (facts : Facts M) {X : Type} {Γ : Ctx M X}

variable (w : HasW G) (C : M.F) (P : Axis M)

def cells := product G (old G) (names W)

omit [LinearOrder M.N] [Zero M.N] in
theorem cellsPaid (w : HasW G) : Paid (cells W) :=
  productPaid G _ _ w (R5TRPropagate.paid G w) (namesPaid W)

def Picked (H : M.F) (s b x : M.R) := G.edge H (G.pair s b) (embed G x)
def InUnion (H : M.F) (s x : M.R) := ∃ b, (names W).has b ∧ Picked (G:=G) H s b x

omit [LinearOrder M.N] [Zero M.N] in
theorem unionLow {H : X → M.F} {s x : X → M.R} (v : Term Γ.fam H) (a : Real Γ s)
    (b : Real Γ x) : Simple Γ (fun u => InUnion W (H u) (s u) (x u)) := by
  refine exR ?_
  intro _ _ _ r _ t
  exact ((namesPaid W).low.has t).and (((a.comp r).pair G (real t)).edge G
    ((Real.const _).pair G (b.comp r)) (r.fam v))

def BeforeCut (H : M.F) (s x : M.R) := M.upper x (domain W F f) ∧
  ∀ t, (old G).has t → (old G).lt t s → InUnion W H t x

include w in
theorem beforeLow {H : X → M.F} {s x : X → M.R} (v : Term Γ.fam H) (a : Real Γ s)
    (b : Real Γ x) : Simple Γ (fun u => BeforeCut W F f (H u) (s u) (x u)) := by
  have h := (R5TRPropagate.paid G w).low
  refine (b.elem (Term.const _)).and (allR ?_)
  intro _ _ _ r _ t
  exact (h.has t).imp (((real t).binary (a.comp r) h.lt).imp
    (unionLow W (r.fam v) (real t) (b.comp r)))

def Less (s x y : M.R) := G.edge C (Table.key (G:=G) x (pos f s x))
  (Table.key (G:=G) y (pos f s y))

theorem lessLow {s x y : X → M.R} (a : Real Γ s) (b : Real Γ x) (c : Real Γ y) :
    Simple Γ (fun u => Less f C (s u) (x u) (y u)) :=
  (b.pair G ((posLow f a b).numeral G)).edge G (c.pair G ((posLow f a c).numeral G)) (Term.const _)

def Row (H : M.F) (s b : M.R) : Axis M :=
  ⟨fun x => BeforeCut W F f H s x ∧ Tag f x (pos f s x) b,Less f C s⟩

def input (w : HasW G) : Input M where
  pool H z := Row W F f C H (G.col z G.zero) (G.col z G.one)
  mem := by
    intro _ _ _ _ _ h z x
    have a := G.col_def (real z) (Local.Num.const G.zero)
    exact (beforeLow W F f w h a (real x)).and (tagLow f (real x) (posLow f a (real x))
      (G.col_def (real z) (Local.Num.const _)))
  cmp := fun _ z x y => lessLow f C (G.col_def (real z) (Local.Num.const _)) (real x) (real y)

omit [LinearOrder M.N] [Zero M.N] in
theorem sides (G : Ground M) (x y : M.R) :
    G.col (G.pair x y) G.zero = x ∧ G.col (G.pair x y) G.one = y :=
  ⟨M.real_ext fun j => (G.col_mem _ _ j).trans (G.left _ _ _),
   M.real_ext fun j => (G.col_mem _ _ j).trans (G.right _ _ _)⟩

theorem readInput (H : M.F) (s b : M.R) : (input W F f C w).pool H (G.pair s b) =
    Row W F f C H s b := by
  simp only [input,(sides G s b).1,(sides G s b).2]

def Mothers (H : M.F) (s b q : M.R) := ∀ i, ∃ d x,
  (names W).has d ∧ (names W).lt d b ∧ G.col x G.zero = Register.mom G q i ∧
  Picked (G:=G) H s d x

def Keep (H : M.F) (s b : M.R) := (∃ q tok, b = stamp G (G.pair q tok) ∧
  G.edge (tokens W F) q tok ∧ Mothers W H s b q) ∧
  ∀ t, (old G).has t → (old G).lt t s → G.edge H (G.pair t b) (stop G)

omit [LinearOrder M.N] [Zero M.N] in
theorem mothersLow {H : X → M.F} {s b q : X → M.R} (v : Term Γ.fam H) (a : Real Γ s)
    (z : Real Γ b) (u : Real Γ q) : Simple Γ (fun j => Mothers W (H j) (s j) (b j) (q j)) := by
  refine allN ?_
  intro _ _ _ r _ i
  refine exR ?_
  intro _ _ _ l _ y
  refine exR ?_
  intro _ _ _ p _ x
  have d := real (p.real y)
  have t := l.trans p
  have c := r.trans t
  have h := (namesPaid W).low
  exact (d.unary h.has).and ((d.binary (z.comp c) h.lt).and
    (((G.col_def (real x) (Local.Num.const _)).eq (Register.momLow (u.comp c) (num (t.num i)))).and
      (((a.comp c).pair G d).edge G ((Real.const _).pair G (real x)) (c.fam v))))

omit [LinearOrder M.N] [Zero M.N] in
include w in
theorem keepLow {H : X → M.F} {s b : X → M.R} (v : Term Γ.fam H) (a : Real Γ s)
    (z : Real Γ b) : Simple Γ (fun j => Keep W F (H j) (s j) (b j)) := by
  refine Simple.and (exR ?_) (allR ?_)
  · intro _ _ _ r _ q
    refine exR ?_
    intro _ _ _ k _ t
    have p := r.trans k
    have u := real (k.real q)
    exact ((z.comp p).eq ((Real.const _).pair G (u.pair G (real t)))).and
      ((G.edge_def (Term.const _) (k.real q) t).and
        (mothersLow W (p.fam v) (a.comp p) (z.comp p) u))
  intro _ _ _ r _ t
  have h := (R5TRPropagate.paid G w).low
  exact (h.has t).imp (((real t).binary (a.comp r) h.lt).imp
    (((real t).pair G (z.comp r)).edge G (Real.const _) (r.fam v)))

def FirstPool (H : M.F) (s b : M.R) := ∀ d, (names W).has d → (names W).lt d b →
    ¬Bad G (Row W F f C H s d)

include w in
theorem firstLow {H : X → M.F} {s b : X → M.R} (v : Term Γ.fam H) (a : Real Γ s)
    (z : Real Γ b) : Simple Γ (fun j => FirstPool W F f C (H j) (s j) (b j)) := by
  refine allR ?_
  intro _ _ _ r _ d
  have h := (namesPaid W).low
  refine (h.has d).imp (((real d).binary (z.comp r) h.lt).imp (Simple.neg (exR ?_)))
  intro _ _ _ k _ u
  have p := r.trans k
  simp only [←readInput W F f w C]
  refine ((a.comp p).pair G (real (k.real d))).use
    (P:=fun i y => Stream G ((input W F f C w).pool (H _) y).has
      ((input W F f C w).pool (H _) y).lt _) ?_
  exact fun _ l _ t => (input W F f C w).stream G ((p.trans l).fam v) t (l.real u)

def Admits (H : M.F) (s b : M.R) := Keep W F H s b ∨ FirstPool W F f C H s b

def Win (H : M.F) (s b x : M.R) := Admits W F f C H s b ∧
    ∃ u, Chosen G P (Row W F f C H s b) u ∧ ∃ i, G.col u i = x

def Rule (H : M.F) (z y : M.R) :=
    let s := G.col z G.zero
    let b := G.col z G.one
    (y = stop G ∧ Keep W F H s b) ∨ ∃ x, y = embed G x ∧ Win W F f C P H s b x

include w in
theorem ruleLow (p : Paid P) : Lower (M:=M) (Rule W F f C P) := by
  intro _ _ _ _ _ h z y
  have a := G.col_def (real z) (Local.Num.const G.zero)
  have b := G.col_def (real z) (Local.Num.const G.one)
  refine ((Simple.eqR y (Term.const _)).and (keepLow W F w h a b)).or (exR ?_)
  intro _ _ _ r _ x
  have t := (keepLow W F w h a b).or (firstLow W F f w C h a b)
  refine ((real (r.real y)).eq ((Real.const _).pair G (real x))).and
    (Simple.and (t.comp r) (exR ?_))
  intro _ _ _ k _ u
  have j := r.trans k
  refine Simple.and ?_ (exN ?_)
  · refine ((input W F f C w).chosenLow G P p.low (j.fam h) (j.real z) u).congr ?_
    intro i; rfl
  exact fun _ l _ i => (G.col_def (real (l.real u)) (num i)).eq (real ((k.trans l).real x))

include w in
theorem build (sch : RealClock.Scheme G) (p : Paid P) :
    ∃ H, Chart G (cells W) (Rule W F f C P) H :=
  (cellsPaid W w).recurse sch (ruleLow W F f w C P p)

end
end R5TRBooks
