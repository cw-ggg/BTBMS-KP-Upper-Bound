import R5TRNeighborsRecover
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

variable {f} {A tag : M.R} {L U : M.N}
open R5TRPrice (cost costAt history dropAt)
variable {tok u v γ : M.R}
open R5TRPropagate (event)
open R5TRBooks (Lex Terminal compareAt lexTrans)
variable {B P : Axis M} {S T₀ : M.F}

/-- Only the addressed column must agree. A chosen alias can have
a different unused log tail. -/
def SameColumn (G : Ground M) (x y : M.R) := ∃ s a d e,
  G.col x G.zero = mother G s a d ∧ G.col y G.zero = mother G s a e

def Below (G : Ground M) (P B : Axis M) (x y : M.R) :=
  ∀ v, Chosen G P B v → ∃ i, SameColumn G y (G.col v i) ∧ B.lt x (G.col v i)

theorem paidBy (d : B.Defined) (tr : Transitive B) (p : Paid P)
    (sub : ∀ x, B.has x → P.has x) (rate : ∀ a b, B.has a → B.has b → cost f a < cost f b → P.lt a b)
    (mem : B.has x) (lt : cost f x < cost f y) (cmp : Below G P B x y) :
    GoodAt G B x := by
  by_cases bad : Bad G B
  · obtain ⟨v,h,_⟩ := chooseBad G _ B p d sub bad
    obtain ⟨i,⟨_,_,_,_,a,b⟩,small⟩ := cmp v h
    rw [costAt f a] at lt
    exact R5TRPropagate.cheaper h mem small (rate _ _ mem (h.1.1 i) (by rw [costAt f b]; exact lt)) tr
  exact ⟨mem,fun ⟨v,h,_⟩ => bad ⟨v,h⟩⟩

theorem poolDefined (w : HasW G) (S T₀ : M.F) (γ : M.R) : (firstPool W F f T₀ S γ).Defined := by
  unfold firstPool
  rw [←R5TRBooks.readInput W F f w T₀]
  exact (R5TRBooks.input W F f T₀ w).defined _ _

theorem poolTrans (facts : Facts M) (term : Terminal W f T₀) (S : M.F) (γ : M.R) :
    Transitive (firstPool W F f (R5TRBooks.compare W f T₀) S γ) := by
  intro a b c _ _ _ u v
  exact (compareAt W f T₀ _ _ _ _).mpr (lexTrans facts term
    ((compareAt W f T₀ _ _ _ _).mp u) ((compareAt W f T₀ _ _ _ _).mp v))

local notation "row₁" => firstPool W F f (R5TRBooks.compare W f T₀) S

/-- The original pool has its original carrier, price, and cursors. In
the bad case the only local bound used concerns its unique least sequence. -/
theorem oldPay (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (w : HasW G) (token : G.edge (tokens W F) q tok) (term : Terminal W f T₀)
    (past : ¬ Current G v) (symbol : fourth G v = oldSymbol G γ)
    (bound : ∀ x y, Located f q u x → OldPair f γ x y → (row₁ γ).has x → (row₁ γ).has y →
      Below G (R5TRPrice.price f W F w) (row₁ γ) x y)
    (used : (children f (frozen W f facts) W F q tok w).Used v u) :
    ∃ x, Located f q u x ∧ GoodAt G (row₁ γ) x := by
  obtain ⟨x,y,loc,l,h⟩ := recover facts chart w token past used
  rcases h with ⟨z,_⟩|⟨β,z,g,p⟩
  · exact (apart G _ _ (z.symm.trans symbol)).elim
  obtain rfl := (G.pair_eq (G.pair_eq (G.pair_eq (z.symm.trans symbol)).2).2).2
  obtain ⟨a,b⟩ := p (R5TRBooks.compare W f T₀) S
  exact ⟨x,loc,paidBy (poolDefined w _ _ _) (poolTrans facts term _ _) (R5TRPrice.paid f W F w)
    (fun _ h => h.1.1) (fun _ _ _ _ t => .inl t) a l
    (bound _ _ loc g a b)⟩
end
end R5TRNeighbors
