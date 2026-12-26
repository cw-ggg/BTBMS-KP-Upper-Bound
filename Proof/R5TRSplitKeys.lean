import R5TRSplitRebase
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
open scoped Classical
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred) (D : Frozen G)

def colors := sum G (point G) (sum G (point G) (sum G D.names (sum G (numbers G) (numbers G))))

omit [LinearOrder M.N] [Zero M.N] in
theorem colorsPaid : Paid (colors D) :=
  sumPaid G _ _ (pointPaid G) (sumPaid G _ _ (pointPaid G) (sumPaid G _ _ D.paid
    (sumPaid G _ _ (numbersPaid G) (numbersPaid G))))

def recolor (G : Ground M) (l : M.N) := extend G (extend G (extend G (offsets G R l)))

theorem recolorLow {l : X → M.N} {x y : X → M.R} (s : Local.Num Γ l)
    (a : Real Γ x) (b : Real Γ y) : Simple Γ (fun i => recolor R G (l i) (x i) (y i)) := by
  refine extendLow G (p:=fun i => extend G (extend G (offsets G R (l i)))) a b ?_
  intro _ _ π k _ _ u v
  refine extendLow G (p:=fun i => extend G (offsets G R (l (π i)))) u v ?_
  intro _ _ ρ r _ _ o q
  refine extendLow G (p:=fun i => offsets G R (l (π (ρ i)))) o q ?_
  intro _ _ _ w _ _ z g
  exact offsetsLow G R (s.comp (k.trans (r.trans w))) z g

variable {R} {m : ℕ} {path : R5TRClock.Path m G} (f : Frame path R)

include f in
theorem changeAt (facts : Facts M) (l : M.N) : Change D.alphabet (colors D) (recolor R G l) :=
  extendChange G _ (extendChange G _ (extendChange G _ (offsetChange f facts l)))

/-- A block key keeps the entire root and all subtrees. -/
def Key (R : RawModel M.pred) (p : M.R) (a H l r : M.N) (y : M.R) :=
  ∀ i, recolor R G l (D.letter R p a (part R H l r) i) (G.col y i)

include f in
theorem keyLow {p y : X → M.R} {a H l r : X → M.N} (d : Real Γ p) (u : Local.Num Γ a)
    (v : Local.Num Γ H) (b : Local.Num Γ l) (c : Local.Num Γ r) (w : Real Γ y) :
    Simple Γ (fun i => Key D R (p i) (a i) (H i) (l i) (r i) (y i)) := by
  have t := appLow (R:=R) (program_pr pr_portion) (v.pair G (b.pair G c))
  unfold Key part
  rw [←f.p.pack]
  exact allN fun _ k _ i => recolorLow R (b.comp k)
    (D.letterLow R (d.comp k) (u.comp k) (t.comp k) (num i)) (G.col_def (w.comp k) (num i))

include f in
theorem keyExists (facts : Facts M) (p : M.R) (a H l r : M.N) : ∃! y, Key D R p a H l r y := by
  let b := part R H l r
  let y i := ((changeAt D f facts l).one _ (D.letterMem R p a b i)).choose
  have one i := ((changeAt D f facts l).one _ (D.letterMem R p a b i)).choose_spec
  have low : ∀ {Y : Type} {Δ : Ctx M Y} {i : Y → M.N}, Local.Num Δ i → Real Δ (fun j => y (i j)) := by
    intro Y Δ i d
    constructor
    intro Z Θ π k t e
    refine (recolorLow R (G:=G) (Local.Num.const l) (D.letterLow R (Real.const p) (Local.Num.const a)
      (Local.Num.const b) (d.comp k)) (real e)).congr fun j => ?_
    exact ⟨fun h => ((one _).2 _ h).symm,fun h => h ▸ (one _).1⟩
  obtain ⟨v,e⟩ := G.of_bits (P:=fun i j => M.lower j (y i))
    (fun i j => (num j).mem (low (num i)))
  have eq (i) : G.col v i = y i := M.real_ext (e i)
  refine ⟨v,fun i => by rw [eq]; exact (one _).1,fun z h => ?_⟩
  by_contra ne
  obtain ⟨i,_,g⟩ := Words.first G ne
  exact g (((one _).2 _ (h i)).trans (eq i).symm)

variable {D} {p x y : M.R} {a H l r : M.N}

include f in
theorem translate (facts : Facts M) (h : l ≤ r) (e : r ≤ width R H)
    (u : D.Whole R p a H x) (v : Key D R p a H l r y) {i : M.N}
    (t : i < len R (part R H l r)) :
    recolor R G l (G.col x (add R (offset R H l) i)) (G.col y i) := by
  obtain ⟨b,d,_⟩ := D.existsWhole R p a (part R H l r)
  rw [exactLetter f facts h e u d t,d]
  exact v i
end
end R5TRSplit
