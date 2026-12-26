import R5TRNeighborsPaint
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRNeighbors
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

variable {u v : M.R}

include f in
theorem reflect (facts : Facts M) (px : Paint D R p a r H x) (py : Paint D R q b r J y)
    (sx : D.Whole R p a H u) (sy : D.Whole R q b J v) :
    Words.wins G (colors D) x y i ↔ Words.wins G D.alphabet u v i := by
  let C := changeAt D f facts r
  have a₁ (j) : D.alphabet.has (G.col u j) := by rw [sx]; exact D.letterMem ..
  have a₂ (j) : D.alphabet.has (G.col v j) := by rw [sy]; exact D.letterMem ..
  have r₁ (j) : recolor R G r (G.col u j) (G.col x j) := by rw [sx]; exact px j
  have r₂ (j) : recolor R G r (G.col v j) (G.col y j) := by rw [sy]; exact py j
  have b₁ (j) := C.mem _ _ (a₁ j) (r₁ j)
  have b₂ (j) := C.mem _ _ (a₂ j) (r₂ j)
  have left (j) := C.strict _ _ _ _ (a₁ j) (a₂ j) (r₁ j) (r₂ j)
  have right (j) := C.strict _ _ _ _ (a₂ j) (a₁ j) (r₂ j) (r₁ j)
  have eq (j) (e : G.col u j = G.col v j) : G.col x j = G.col y j :=
    (C.one _ (a₁ j)).unique (r₁ j) (by rw [e]; exact r₂ j)
  have ord := (colorsPaid D).order
  refine ⟨fun e => ⟨?_,?_⟩,fun e => ⟨fun j l => eq _ (e.1 _ l),left _ e.2⟩⟩
  · intro j l
    rcases D.alphabetPaid.order.tri _ _ (a₁ j) (a₂ j) with lt|same|lt
    · exact (ord.irrefl _ (b₂ j) (by have w := left _ lt; rwa [e.1 _ l] at w)).elim
    · exact same
    exact (ord.irrefl _ (b₁ j) (by have w := right _ lt; rwa [←e.1 _ l] at w)).elim
  rcases D.alphabetPaid.order.tri _ _ (a₁ i) (a₂ i) with lt|same|lt
  · exact lt
  · exact (ord.irrefl _ (b₁ i) (by have w := e.2; rwa [←eq _ same] at w)).elim
  exact (ord.irrefl _ (b₁ i) (ord.trans _ _ _ (b₁ i) (b₂ i) (b₁ i) e.2 (right _ lt))).elim

abbrev shifted (R : RawModel M.pred) (a H i : M.N) :=
  copy R a (leftEnd R a H i) (rightEnd R a H i) (piece R a H i)

include f in
theorem atRoot (facts : Facts M) (h : R.S i < count R a H)
    (left : Key D R p a H (root R a H i) (root R a H (R.S i)) x)
    (right : Key D R p a H (root R a H (R.S i)) (root R a H (R.S (R.S i))) y)
    (sx : D.Whole R p a (shifted R a H i) u) (sy : D.Whole R p a (piece R a H (R.S i)) v) :
    Words.wins G (colors D) x y d ↔ Words.wins G D.alphabet u v d := by
  have lt : i < R.S i := by rw [R.s]; exact R.M.lt_next _
  exact reflect f facts (repaint f facts (bounds facts (lt.trans h)).1 left) right sx sy

end
end R5TRNeighbors
