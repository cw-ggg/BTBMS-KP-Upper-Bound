import R5TRExtraOrderBase
import R5TRMixedWeak
import R5TRNeighborsFrozen
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRExtraOrder
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRSibling (AtName Chain dictionary readName)
open R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {F F' : M.F} {W : Window G} {q tok p b d t y x : M.R} {i j k : M.N}
open R5TRSplit R5TRNeighbors
open R5TRLastWord (trunk cutRoot)
variable {s a H J l u n : M.N}

/-- Low numbers occurring on this actual tape are resolved by the immutable chain. -/
def Supported (f : Frame path R) (p : M.R) (a H : M.N) := ∀ i k,
  raw R H i = R.S (R.S k) → k < owner R a → ∃ b, AtName f p k b

namespace Back
variable (c : Back W F f) (facts : Facts M)
include c facts

theorem height (w : Written G (axis W) F (mother G s a p)) (v : f.At s a j k H) :
    Supported f (mother G s a p) a H := by
  intro t n read old
  obtain ⟨tag,mem,edge⟩ := w
  obtain ⟨_,r,D,A,_,_,eq,l,_⟩ := c _ _ mem edge
  obtain ⟨rfl,rfl,rfl⟩ := motherInj eq
  obtain ⟨i,b⟩ := inspectOld facts (f.p.valid s) D (R.M.S r) j k H t n
  open R5TRNest in
    unfold Probe LinkAt seekAt idAt node at b
  simp only [R.get] at b
  obtain ⟨z,root,closed⟩ := l.1
  have step (lt : i < R.M.S r) := l.2 i lt
  obtain ⟨lt,e,_⟩ := b (by rw [R.z]; exact ((R5TRNest.readAns facts root).1 closed).trans R.z) v read old
    (by
      intro lt
      obtain ⟨d,B,w,g,y⟩ := step lt
      rw [congrFun R.s i]
      exact ⟨(R5TRNest.readAns facts w).2 _ _ g,y⟩)
  exact ⟨_,_,_,_,_,i,rfl,l,lt,e,rfl⟩

theorem body (w : Written G (axis W) F (mother G s a p))
    (src : program pr_column R (R.pair (f.p.stateAt s) a) = R.S j)
    (e : H = trunk R (f.p.stateAt s) a ∨
      H = cutRoot R j (program pr_skip R j) (trunk R (f.p.stateAt s) a)) :
    Supported f (mother G s a p) a H := by
  intro t n read old
  obtain ⟨tag,mem,edge⟩ := w
  obtain ⟨_,r,D,A,_,_,eq,l,_⟩ := c _ _ mem edge
  obtain ⟨rfl,rfl,rfl⟩ := motherInj eq
  obtain ⟨i,lt,g,_⟩ := R5TRMixed.oldIndex facts l src e read old
  exact ⟨_,_,_,_,_,i,rfl,l,lt,g,rfl⟩

local notation "D₀" => dictionary W f facts

theorem namesAt (w : Written G (axis W) F p) (h : Supported f p a H)
    (word : (D₀).Whole R p a H x) (r : raw R H i = R.S (R.S k)) (l : k < owner R a) :
    ∃ b, AtName f p k b ∧ G.col x i = R5TRLastWord.named G b := by
  obtain ⟨b,v⟩ := h _ _ r l
  exact ⟨b,v,(R5TRLastWord.earlier f facts word r l).trans
    (congrArg (R5TRLastWord.named G) (c.query facts w v))⟩

theorem orderOf (w : Written G (axis W) F p) (h : Supported f p a H) (g : Supported f p a J) :
    OldOrder D₀ R p a H J := by
  intro t u v x y lt old
  obtain ⟨b,r⟩ := h _ _ x (lt.trans old)
  obtain ⟨d,z⟩ := g _ _ y old
  rw [c.query facts w r,c.query facts w z]
  exact c.ordered facts w z r lt

theorem pieces (w : Written G (axis W) F p) (h : Supported f p a H) (lt : R.S i < count R a H) :
    OldOrder D₀ R p a (piece R a H (R.S i)) (shifted R a H i) := by
  apply c.orderOf facts w
  · exact fun _ _ r l => h _ _ (sourcePiece facts lt r) l
  have small : i < R.S i := by rw [R.s]; exact R.M.lt_next _
  exact fun _ _ r l => h _ _ (sourcePiece facts (small.trans lt) (unshift facts l r)) l

theorem neighbors (sel : ∀ i, Written G (axis W) F (Rows.mother G (G.col q i))) :
    Neighbors f D₀ q := by
  intro z s a j d k H i x y eq src lt left right
  have w := sel z
  have u : Rows.mother G (G.col q z) = mother G s a d := by
    rw [eq,name,(Rows.fields _ _ _).2]
  rw [u] at w left right
  exact weakAt facts src lt (c.pieces facts w (c.height facts w src) lt) left right

theorem adjacentBody (w : Written G (axis W) F (mother G s a p))
    (src : program pr_column R (R.pair (f.p.stateAt s) a) = R.S j)
    (eq : H = trunk R (f.p.stateAt s) a) (lt : R.S i < count R a H)
    (left : Key D₀ R (mother G s a p) a H (root R a H i) (root R a H (R.S i)) x)
    (right : Key D₀ R (mother G s a p) a H (root R a H (R.S i)) (root R a H (R.S (R.S i))) y) :
    ∀ d, ¬Words.wins G (colors D₀) x y d :=
  R5TRMixed.weakAt facts (f:=f) ⟨s,j,src,eq⟩ lt (c.pieces facts w (c.body facts w src (.inl eq)) lt) left right

/-- On one written record and any supported tapes, the primitive strict
comparison is exactly the comparison after replacing early numbers. -/
theorem rebase (w : Written G (axis W) F p) (h : Supported f p a H) (g : Supported f p a J)
    (u : (D₀).Whole R p a H x) (v : (D₀).Whole R p a J y) :
    Before R H J ↔ (D₀).Lt x y := by
  have forward {B C : M.N} {z t : M.R} (r : Supported f p a B) (s : Supported f p a C)
      (b : (D₀).Whole R p a B z) (d : (D₀).Whole R p a C t) (lt : Before R B C) : (D₀).Lt z t := by
    obtain ⟨i,eq,l⟩ := discrepancy facts lt
    exact ⟨i,fun n e => R5TRLastWord.rawEq f b d (eq _ (by rwa [R.less] at e)),
      rawStrict f facts b d (c.orderOf facts w r s) l⟩
  refine ⟨forward h g u v,fun l => ?_⟩
  obtain ⟨i,r,o⟩ := l
  have m (n) : (D₀).alphabet.has (G.col x n) := by rw [u]; exact Frozen.letterMem ..
  rcases (R5TRRegistration.laws R facts H J J).2.2 with t|rfl|t
  · exact t
  · exact (different u ⟨r,o⟩ (R5TRLastWord.rawEq f u v rfl)).elim
  obtain ⟨j,s,d⟩ := forward g h v u t
  rcases Words.triN G i j with lt|rfl|lt
  · exact ((D₀).alphabetPaid.order.irrefl _ (m i) (by rwa [s _ lt] at o)).elim
  · have n : (D₀).alphabet.has (G.col y i) := by rw [v]; exact Frozen.letterMem ..
    exact ((D₀).alphabetPaid.order.irrefl _ (m i)
      ((D₀).alphabetPaid.order.trans _ _ _ (m i) n (m i) o d)).elim
  exact ((D₀).alphabetPaid.order.irrefl _ (m j) (by rwa [←r _ lt] at d)).elim
end Back
end
end R5TRExtraOrder
