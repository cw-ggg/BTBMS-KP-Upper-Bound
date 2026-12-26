import R5TRAdvanceCoverAlign
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
namespace R5TRAdvanceCover
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRRegistration
open R5TRAdvance.Native
open R5TRNest (sees)
noncomputable section
section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def Extend (x n a r b d J : N) := runs R x n a R.zero = R.S a ∧
  (runs R x n a r = R.S b →
  current R x n b = R.S (R.pair (R.S (program pr_number R d)) J) → sees R b d →
    runs R x n a (R.S r) = R.S d)
end

theorem extendStd (x n a r b d J : ℕ) : Extend U x n a r b d J := by
  unfold Extend runs current sees
  simp only [program_std,pair_std,prod_std,zero_std,succ_std,ofNat_nat,encode_nat,some_iff]
  refine ⟨rfl,?_⟩
  intro w e g
  rw [walk,Function.iterate_succ_apply',←walk,w,R5TRAdvance.Native.move,Option.bind_some,jump,e,Option.bind_some]
  exact g

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}

theorem extend (facts : Facts M) (R : RawModel M.pred) (x n a r b d J : M.N) : Extend R x n a r b d J := by
  have t := transfer facts R (P:=fun B z => Extend B (B.left (B.left (B.left z)))
    (B.right (B.left (B.left z))) (B.left (B.right (B.left z))) (B.right (B.right (B.left z)))
    (B.left (B.right z)) (B.left (B.right (B.right z))) (B.right (B.right (B.right z))))
    (by unfold Extend runs current sees; track_pr) (fun _ => extendStd _ _ _ _ _ _ _)
    (R.pair (R.pair (R.pair x n) (R.pair a r)) (R.pair b (R.pair d J)))
  simp only [R.left_pair,R.right_pair] at t
  exact t

open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRReadback R5TRAssembly R5TRHigher
open R5TRHigher.Join R5TRBooks R5TRPropagate R5TRFibres R5TRAdvance
variable {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s}
  {n : ℕ} {r t b x y z q tok : M.R} {l d₁ d₂ : M.N} {e g : M.R}

def PathAt (f : Frame path R) (l Q B : M.N) (y : M.R) :=
  ∃ c d k, G.col y G.zero = mother G l c d ∧ Native.runs R (f.p.stateAt l) Q B k = R.S c

theorem pathAtLow (f : Frame path R) (l Q B : M.N) : Unary (M:=M) (PathAt f l Q B) := by
  intro _ _ _ y
  refine exN ?_
  intro _ _ _ r _ c
  refine exR ?_
  intro _ _ _ h _ d
  refine exN ?_
  intro _ _ _ e _ k
  have o := h.trans e
  have v := num (o.num c)
  have z := (Local.Num.const (R.pair (R.pair (f.p.stateAt l) Q) B)).pair G (num k)
  have g := (appLow (R:=R) (program_pr Native.pr_walk) z).eq (v.next G)
  unfold Ground.pack Ground.succ at g
  rw [f.p.pack,f.p.succ] at g
  exact ((G.col_def (real ((r.trans o).real y)) (Local.Num.const _)).eq
    (motherLow G (Local.Num.const _) v (real (e.real d)))).and g

local notation "pg" => u.r.p
local notation "atR" => u.r.p.cursor.atCut r
local notation "Q" => R.pair d₁ ((atR) x)
local notation "hx" => Drop u n q tok t r x b
local notation "hy" => Sender u q t r b x z y
local notation "src" => G.col x G.zero = mother G l d₁ e
local notation "dst" => G.col y G.zero = mother G l d₂ g

/-- 只需同一真实路径的中间项读回母槽。不要求末项再走一步。 -/
def Following (a : Start f facts) (p : Page G) (r b z y : M.R) (l Q₀ : M.N) := ∃ w L,
  G.col w G.zero = z ∧ G.col w L = y ∧ ∀ i, M.pred lessIndex i L →
    Hop a p r b (G.col w i) (G.col w (G.succ i)) ∧
    Respond f l Q₀ (G.col w i) (p.cursor.atCut r (G.col w i))

theorem follow (h : hx) (p : hy) (ex : src) (ey : dst)
    (way : Following a (pg) r b z y l Q) : Reached f l Q z d₂ := by
  obtain ⟨_,zz,⟨_,B,_,_,D,_,xEq,eq,_,_⟩,_⟩ := p.source
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans xEq)
  obtain ⟨w,L,first,last,hops⟩ := way
  let P := fun i => i ≤ L → PathAt f l Q B (G.col w i)
  have low : Simple (numCtx M) P := by
    have z := ((Local.Num.const L).lt (num (numId M))).neg
    rw [R.less] at z
    simp only [not_lt] at z
    exact z.imp ((G.col_def (Real.const w) (num (numId M))).unary (pathAtLow f l Q B))
  suffices ∀ i, P i by
    obtain ⟨c,d,k,yy,route⟩ := this L le_rfl
    rw [last] at yy
    obtain ⟨_,rfl,rfl⟩ := motherInj (ey.symm.trans yy)
    exact ⟨B,_,k,zz.trans eq,route⟩
  apply G.induction low
  · intro _
    rw [first]
    exact ⟨B,_,_,zz.trans eq,(extend facts R _ _ B B B B B).1⟩
  intro i ih hi
  have lt := G.ar.lt_succ i
  rw [R.less] at lt
  obtain ⟨c,d,k,atC,run⟩ := ih (lt.le.trans hi)
  obtain ⟨⟨_,⟨_,_,_,_,_,atI,atNext,q',H,hit,seen⟩,_⟩,read⟩ := hops i (by rw [R.less]; exact lt.trans_le hi)
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (atC.symm.trans atI)
  have colI := R5TRAdvance.exactColumn (a:=a) (u.r.sound.source _ (u.r.sound.prev _ h.adj.2.1 _
    (by
      rcases (G.ar.pred i) with rfl|⟨j,rfl⟩
      · rw [first]; exact p.selected
      exact (hops j (by rw [R.less]; exact (by have m := G.ar.lt_succ j; rw [R.less] at m; exact m.trans (lt.trans_le hi)))).1.1)).1.1) atC
  have ht := (read _ _ atC).trans ((slot_of_column R facts colI _).symm.trans hit)
  have num := resolveNumber facts seen
  rw [←num] at ht seen
  exact ⟨_,_,_,atNext,(extend facts R _ _ _ _ _ _ _).2 run ht seen⟩
end
end R5TRAdvanceCover
