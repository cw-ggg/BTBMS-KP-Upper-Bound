import R5TRPriceMinimum
import R5TRLastWord
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRPrice
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open scoped R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {X : Type} {Γ : Ctx M X}
open OneY.PairPTO OneY.PairPTO.Calibration Encodable Denumerable
open GapStudy.ThreeSort.Arithmetic OmegaY.PTO.Sentence
open R5TRSplit (Change extendChange addLt)
open R5TRLastWord (Trail trail strip)
variable {D : Frozen G} {u v z w : M.R} {d m' i n : M.N}

def Legal (D : Frozen G) (x : M.R) := ∀ j, D.alphabet.has (G.col x j)

omit [LinearOrder M.N] [Zero M.N] in
theorem lexOrder (D : Frozen G) : Linear M (Legal D) D.Lt := by
  have ord := D.alphabetPaid.order
  constructor
  · rintro x a ⟨j,_,l⟩; exact ord.irrefl _ (a j) l
  · rintro x y z a b c ⟨i,s,l⟩ ⟨j,t,r⟩
    rcases Words.triN G i j with e|rfl|e
    · exact ⟨i,fun k o => (s k o).trans (t k (G.ar.linear.trans _ _ _ o e)),by rwa [←t i e]⟩
    · exact ⟨i,fun k o => (s k o).trans (t k o),ord.trans _ _ _ (a i) (b i) (c i) l r⟩
    exact ⟨j,fun k o => (s k (G.ar.linear.trans _ _ _ o e)).trans (t k o),by rwa [s j e]⟩
  intro x y a b
  by_cases eq : x = y
  · exact .inr (.inl eq)
  obtain ⟨i,s,h⟩ := Words.first G eq
  rcases ord.tri _ _ (a i) (b i) with l|e|l
  · exact .inl ⟨i,s,l⟩
  · exact (h e).elim
  exact .inr (.inr ⟨i,fun j r => (s j r).symm,l⟩)

def offset (G : Ground M) (R : RawModel M.pred) (d : M.N) (x y : M.R) :=
  ∃ j, G.numeral j = x ∧ G.numeral (add R d j) = y

def shift (G : Ground M) (R : RawModel M.pred) (d : M.N) :=
  R5TRSplit.extend G (R5TRSplit.extend G (R5TRSplit.extend G (offset G R d)))

theorem shiftStrict (facts : Facts M) (D : Frozen G) (d : M.N) :
    Change D.alphabet D.alphabet (shift G R d) := by
  refine extendChange G _ (extendChange G _ (extendChange G _ ?_))
  constructor
  · rintro _ ⟨j,rfl⟩
    refine ⟨_,⟨j,rfl,rfl⟩,?_⟩
    rintro y ⟨k,e,rfl⟩
    rw [G.numeral_inj e]
  · rintro _ _ _ ⟨_,_,rfl⟩; exact ⟨_,rfl⟩
  rintro _ _ _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩ ⟨a,b,r,s,t⟩
  obtain rfl := G.numeral_inj r
  obtain rfl := G.numeral_inj s
  refine ⟨_,_,rfl,rfl,?_⟩
  rw [R.less] at t ⊢
  exact addLt facts _ t

theorem decompose (facts : Facts M) (le : d ≤ n) : ∃ j, n = add R d j := by
  have g := transfer facts R (P:=fun B z => ¬ B.right z < B.left z →
    B.right z = add B (B.left z) (R5TRTrack.sub B (B.right z) (B.left z)))
    (by track_pr) (by intro z; unfold add R5TRTrack.sub; action_std; omega) (R.pair d n)
  simp only [R.left_pair,R.right_pair] at g
  exact ⟨_,g (not_lt.mpr le)⟩

/-- The two words have a common literal prefix. After it, both tails use
exactly one translation of the true offsets. Earlier names stay fixed. -/
def Insert (G : Ground M) (R : RawModel M.pred) (d l : M.N) (u v w z : M.R) :=
    G.col u R.zero = G.col v R.zero ∧ (∀ j, j < l → G.col w j = G.col z j) ∧
    ∀ j, shift G R d (G.col u (R.S j)) (G.col w (add R l j)) ∧
      shift G R d (G.col v (R.S j)) (G.col z (add R l j))

omit [LinearOrder M.N] [Zero M.N] in
theorem reflectLetter {A : Axis M} {p : M.R → M.R → Prop} (a : Paid A) (c : Change A A p)
    (hu : A.has u) (hv : A.has v) (s : p u w) (t : p v z) :
    (w = z → u = v) ∧ (A.lt w z → A.lt u v) := by
  have hw := c.mem _ _ hu s
  have hz := c.mem _ _ hv t
  rcases a.order.tri _ _ hu hv with l|rfl|l
  · have b := c.strict _ _ _ _ hu hv s t l
    exact ⟨fun e => (a.order.irrefl _ hw (by rwa [←e] at b)).elim,fun _ => l⟩
  · have b := (c.one _ hu).unique s t
    exact ⟨fun _ => rfl,fun e => (a.order.irrefl _ hw (by rwa [←b] at e)).elim⟩
  have b := c.strict _ _ _ _ hv hu t s l
  exact ⟨fun e => (a.order.irrefl _ hw (by rwa [←e] at b)).elim,
    fun l => (a.order.irrefl _ hw (a.order.trans _ _ _ hw hz hw l b)).elim⟩

theorem Insert.reflect (h : Insert G R d m' u v w z) (facts : Facts M)
    (hu : Legal D u) (hv : Legal D v) (hw : Legal D w) (b : D.Lt w z) : D.Lt u v := by
  obtain ⟨j,pre,diff⟩ := (trail R).mp b
  have le : m' ≤ j := le_of_not_gt (fun l => D.alphabetPaid.order.irrefl _ (hw _)
    (show D.alphabet.lt (G.col w j) (G.col w j) by rwa [←h.2.1 j l] at diff))
  obtain ⟨n,rfl⟩ := decompose (R:=R) facts le
  have get (k) := reflectLetter D.alphabetPaid (shiftStrict (R:=R) facts D d) (hu _) (hv _)
    (h.2.2 k).1 (h.2.2 k).2
  exact (trail R).mpr ((strip R h.1 (hu _)).mpr
    ⟨n,fun i l => (get i).1 (pre _ (addLt facts _ l)),(get n).2 diff⟩)

end
end R5TRPrice
