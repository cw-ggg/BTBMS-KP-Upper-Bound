import R5KWideTransferSame

/-! 控制和改放先固定。所选支撑内的任意有序标签和全部低价模板共用这次改放。 -/
set_option autoImplicit false
noncomputable section
namespace R5KWideTransfer
open R5KLowerRestart Route FairRun R5KFullRoute OmegaY.PTO.Gap Ordinal Price
variable {Q : Declared.Order} {S : Finset (Row Q)} {n k : ℕ} {x : Row Q}

structure Labels (S : Finset (Row Q)) (x : Row Q) (k : ℕ) where
  row : ℕ → Row Q
  mem : ∀ i, i < k → row i ∈ S
  inc : ∀ i j, i < j → j < k → Prior Q (row i) (row j)
  low : ∀ i, i < k → Prior Q (row i) x ∨ row i = x

def Labels.cost (g : Labels S x k) (t : Row Q → X) (p : Price) := roll (t ∘ g.row) p

theorem Table.pay {x : Row Q} (t : Table S n) (h : x ∈ S) {y : X} (e : link n (t.slot x) y)
    (g : Labels S x k) {p : Price} (a : FitsAt k p) (m : mark < p) (u : p ≤ rung n) :
    route.Edge (t.slot x) y (g.cost t.slot p) := by
  let G : Stage := ⟨k,fun _ _ _ => False,by intros; contradiction⟩
  have inc : Inc G (t.slot ∘ g.row) := fun i j l b =>
    (t.inner _ (g.mem i (l.trans b)) _ (g.mem j b) (g.inc i j l b)).lt
  have eq := roll_const (rung_fits n 0) (t.slot ∘ g.row)
  rcases u.lt_or_eq with l|rfl
  · have cheap := cost_lt inc a (rung_fits n k) l
    rw [eq] at cheap
    refine e.lower fair (legal_roll _ a m inc ?_) cheap
    intro i b
    rcases g.low i b with r|r
    · exact (t.inner _ (g.mem _ b) _ h r).lt.le
    exact (congrArg t.slot r).le
  unfold Labels.cost
  rw [eq]; exact e

namespace Buffer

def raised (b : Buffer S n) : Table S (n+1) where
  slot := b.read.slot
  tip := b.read.tip
  inner x h y a l := by
    have g := positive S.card n
    have w := b.base x h
    have u := b.apart _ h y a l
    exact mother.uniform (by omega) (by omega)
  last x h := by
    have g := positive S.card n
    have w := b.base x h
    exact mother.uniform (by omega) (b.endLt _ h)

variable (b : Buffer S (n+1)) (c : Row Q) (hc : c ∈ S)

theorem transfer (g : Labels S x k) {p : Price} (a : FitsAt k p) :
    act (b.copy c hc) (g.cost b.read.slot p) = g.cost (b.turn c hc).read.slot p :=
  agree a fun i l => b.image c hc (g.mem i l)

/-- 同一控制边，所有由有序行支撑、原价不高于控制档的模板均可重读。 -/
theorem prices (h : x ∈ S) (g : Labels S x k) {p : Price} (a : FitsAt k p)
    (m : mark < p) (u : p ≤ rung (n+1)) :
    let t := b.read
    let v := (b.turn c hc).read
    let q := g.cost t.slot p
    let r := act (b.copy c hc) q
    route.Edge (t.slot x) t.tip q ∧ route.Edge (v.slot x) (t.slot c) r ∧
    ∀ y ∈ S, Prior Q x y → route.Edge (t.slot x) (t.slot y) q ∧
      route.Edge (v.slot x) (v.slot y) r := by
  let v := (b.turn c hc).raised
  dsimp only
  rw [b.transfer c hc g a]
  exact ⟨b.read.pay h (b.read.last _ h) g a m u,v.pay h (v.last _ h) g a m u,
    fun y d l => ⟨b.read.pay h (b.read.inner _ h _ d l) g a m u,
      v.pay h (v.inner _ h _ d l) g a m u⟩⟩

end Buffer
#print axioms Buffer.prices
end R5KWideTransfer
