import R5KZeroParam

/-! One arithmetic law for every internal arity, including the recovery
of copied edges. The two input numbers are paired with the same arity. -/
set_option autoImplicit false
namespace R5KZero
open OneY.PairPTO.ACA Raw Geo Transfer PlanLanguage PairClause
open OmegaY.PTO Sentence.Local
noncomputable section
variable {N : Type} {W : ℕ → N → N → Prop} {P : N → Prop}

def slice (R : Raw W) (k : N) : N → N → Prop :=
  fun x y => W (indexOf whole.index) (R.pair k x) (R.pair k y)

theorem std_slice (k : ℕ) : slice Raw.standardModel k = Fair.Lt k 0 := by
  funext x y
  change standard (indexOf whole.index) (Nat.pair k x) (Nat.pair k y) = _
  rw [standard_order]
  change sum (Nat.pair k x) (Nat.pair k y) = _
  simp [sum]

namespace Uniform

def widths (z : ℕ) := (stages z.unpair.1 0).width z.unpair.2
def positions (z : ℕ) := (stages z.unpair.1 0).pos z.unpair.2.unpair.1 z.unpair.2.unpair.2
def edges (z u : ℕ) := (stages z.unpair.1 0).edge z.unpair.2 u.unpair.1
  u.unpair.2.unpair.1 u.unpair.2.unpair.2.unpair.1 u.unpair.2.unpair.2.unpair.2

theorem widths_pr : Primrec widths := Primrec.fst.comp (stages_pr.comp
  (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))

theorem positions_pr : Primrec positions := by
  have p := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  exact physical_pr (Primrec.fst.comp Primrec.unpair) (Primrec.fst.comp p) (Primrec.snd.comp p)

theorem edges_pr : PrimrecRel edges := by
  have z := Primrec.unpair.comp (Primrec.fst (α:=ℕ) (β:=ℕ))
  have u := Primrec.unpair.comp (Primrec.snd (α:=ℕ) (β:=ℕ))
  have p := Primrec.unpair.comp (Primrec.snd.comp u)
  have xy := Primrec.unpair.comp (Primrec.snd.comp p)
  exact edge_pr (Primrec.fst.comp z) (Primrec.snd.comp z) (Primrec.fst.comp u)
    (Primrec.fst.comp p) (Primrec.fst.comp xy) (Primrec.snd.comp xy)

theorem fresh : ∃ d, leftIndex < d ∧ rightIndex < d ∧ lessIndex < d := by
  have h (x y z : ℕ) : ∃ d, x < d ∧ y < d ∧ z < d := ⟨x+y+z+1,by omega,by omega,by omega⟩
  exact h _ _ _

def base := fresh.choose
def tag (i : ℕ) := base + i
def names (i : ℕ) := tag (min i 6)

def symbols (a b e : ℕ) : ℕ → Symbol
  | 0 => .first a
  | 1 => .first b
  | 2 => .fixed succIndex
  | 3 => .fixed lookupIndex
  | 4 => .param
  | 5 => .fixed (runIndex (.const 1))
  | 6 => .fixed zeroIndex
  | 7 => .first e
  | 8 => .both (indexOf whole.index)
  | _ => .fixed zeroIndex

def slots (a b e i : ℕ) : Symbol :=
  if i < base then .fixed i else symbols a b e (i-base)

def voc (R : Raw W) (k : N) (a b e : ℕ) := interpret R k ∘ slots a b e

theorem slot (R : Raw W) (k : N) (a b e i : ℕ) :
    voc R k a b e (tag i) = interpret R k (symbols a b e i) := by
  unfold voc tag
  rw [Function.comp_apply,slots,if_neg (Nat.not_lt.mpr (Nat.le_add_right base i)),Nat.add_sub_cancel_left]

theorem less (R : Raw W) (k : N) (a b e : ℕ) :
    voc R k a b e lessIndex = W lessIndex := by
  unfold voc;rw [Function.comp_apply,slots,if_pos (show lessIndex < base from fresh.choose_spec.2.2)]
  rfl

def shifted (R : Raw W) (k : N) (a b e : ℕ) (G : PairGraph W leftIndex rightIndex) :
    PairGraph (voc R k a b e) leftIndex rightIndex where
  pair := G.pair
  left := G.left
  right := G.right
  fst := G.fst
  snd := G.snd
  inv := G.inv
  L := by
    unfold voc;rw [Function.comp_apply,slots,if_pos (show leftIndex < base from fresh.choose_spec.1)]
    exact G.L
  R := by
    unfold voc;rw [Function.comp_apply,slots,if_pos (show rightIndex < base from fresh.choose_spec.2.1)]
    exact G.R

def ops (R : Raw W) (k : N) (w p : N → N) : ℕ → N → N
  | 0 => fun t => w (R.pair k t)
  | 1 => fun t => p (R.pair k t)
  | 2 => R.S
  | 3 => R.lookup
  | 4 => fun _ => k
  | 5 => fun _ => Sentence.num R 1
  | _ => fun _ => R.zero

def chart (G : PairGraph W leftIndex rightIndex) (R : Raw W) (k : N) (e : ℕ)
    {a b : ℕ} {w p : N → N} (hw : W a = fun x y => w x = y) (hp : W b = fun x y => p x = y) :
    Chart (voc R k a b e) names where
  G := shifted R k _ _ _ G
  op := ops R k w p
  graph i := by
    rw [names,slot]
    match i with
    | 0 =>
      funext x y
      change W a (R.pair k x) y = _;rw [hw];rfl
    | 1 =>
      funext x y
      change W b (R.pair k x) y = _;rw [hp];rfl
    | 2 => exact funext fun x => funext fun y => propext ((R.succ_graph x y).trans eq_comm)
    | 3 => exact funext fun x => funext fun y => propext ((R.lookup_graph x y).trans eq_comm)
    | 4 => rfl
    | 5 => exact Sentence.graph_const R 1
    | i+6 =>
      rw [min_eq_right (by omega)]
      exact funext fun x => funext fun y => propext ((R.zero_graph x y).trans eq_comm)

theorem slice_eq (R : Raw W) (k : N) (a b e : ℕ) :
    voc R k a b e (tag 8) = slice R k := slot R k a b e 8


theorem edge_eq (R : Raw W) (k : N) (a b e : ℕ) :
    voc R k a b e (tag 7) = fun x y => W e (R.pair k x) y := slot R k a b e 7

theorem standard_plan {a b e : ℕ} (k : ℕ)
    (w : standard a = fun x y => widths x = y) (p : standard b = fun x y => positions x = y)
    (f : standard e = edges) :
    (chart (PairGraph.nat standard_left standard_right) Raw.standardModel k e w p).plan (tag 7) =
      stages k 0 := by
  have eqw : (fun i => widths (Nat.pair k i)) = (stages k 0).width := by
    funext i; simp [widths]
  have eqp : (fun i j => positions (Nat.pair k (Nat.pair i j))) = (stages k 0).pos := by
    funext i j;simp [positions]
  have eqe : (fun t l q x y => voc Raw.standardModel k a b e (tag 7) t
      (Nat.pair l (Nat.pair q (Nat.pair x y)))) = (stages k 0).edge := by
    rw [edge_eq,f]
    funext t l q x y
    change edges (Nat.pair k t) (Nat.pair l (Nat.pair q (Nat.pair x y))) = _
    simp [edges]
  change (⟨fun i => widths (Nat.pair k i),fun i j => positions (Nat.pair k (Nat.pair i j)),
    fun t l q x y => voc Raw.standardModel k a b e (tag 7) t
      (Nat.pair l (Nat.pair q (Nat.pair x y)))⟩ : Plan ℕ) = _
  rw [eqw,eqp,eqe]

def projection (h : Transfer standard W P) (R : Raw W) : PairGraph W leftIndex rightIndex where
  pair := R.pair
  left := R.left
  right := R.right
  fst := R.left_pair
  snd := R.right_pair
  inv := R.pair_unpair
  L := by
    rw [Second.Uniform.index_eq h (i:=leftIndex) (j:=fstIndex) (by
      rw [standard_left]
      exact funext fun x => funext fun y => propext (eq_comm.trans (standardModel.fst_graph x y).symm))]
    exact funext fun x => funext fun y => propext ((R.fst_graph x y).trans eq_comm)
  R := by
    rw [Second.Uniform.index_eq h (i:=rightIndex) (j:=sndIndex) (by
      rw [standard_right]
      exact funext fun x => funext fun y => propext (eq_comm.trans (standardModel.snd_graph x y).symm))]
    exact funext fun x => funext fun y => propext ((R.snd_graph x y).trans eq_comm)

theorem transfer [Nonempty N] [LinearOrder N] [Zero N] (h : Transfer standard W P)
    (R : RawModel W) (k : N) : ∃ B : Plan N, B.Internal R.M ∧
      Valid B R.M.S R.M.atIndex k (Sentence.num R.toRaw 1) (slice R.toRaw k) := by
  obtain ⟨a,wa,w,w',_⟩ := h.unary widths_pr
  obtain ⟨b,po,p,p',_⟩ := h.unary positions_pr
  obtain ⟨e,f⟩ := h.pr (r:=edges) edges_pr
  let J := chart (projection h R.toRaw) R.toRaw k e w' p'
  have tr := parameters h R.toRaw (slots a b e) (Syntax.laws names (tag 7) (tag 8))
    (Syntax.pure_laws _ _ _) (by
      intro K ρ
      let I := chart (PairGraph.nat standard_left standard_right) Raw.standardModel K e w p
      apply (Syntax.real_laws I ((less _ _ _ _ _).trans standard_less) (fun _ => rfl)
        (K:=K) (r:=1) (fun _ => rfl) (fun _ => rfl) (tag 7) (tag 8) Nat.zero_le ρ).mpr
      rw [show I.plan (tag 7) = stages K 0 from standard_plan K w p f,slice_eq,std_slice]
      exact canonical K 0) k
  have v := (Syntax.real_laws J ((less _ _ _ _ _).trans R.less) (fun _ => R.z)
    (K:=k) (r:=Sentence.num R.toRaw 1) (fun _ => rfl) (fun _ => rfl)
    (tag 7) (tag 8) R.M.zero (fun _ => k)).mp tr
  rw [show J.op 2 = R.M.S from R.s,show J.atPos = R.M.atIndex from funext fun i =>
    funext fun j => R.get _ _,slice_eq] at v
  refine ⟨J.plan (tag 7),⟨?_,?_,?_⟩,v⟩
  · apply R.M.graph
    intro u z hu hz
    apply (R.relation a ((R.M.K k).pair hu) hz).of_eq
    intro i
    rw [w',← R.p];rfl
  · intro i j di dj
    have d : Fn R.M po := R.M.graph (fun gu gv =>
      (R.relation b gu gv).of_eq (fun _ => by rw [p']))
    change Fn R.M (fun t => po (R.pair k (R.pair (i t) (j t))))
    rw [R.p]
    exact d.comp ((R.M.K k).pair (di.pair dj))
  · intro i j l x y di dj dl dx dy
    change Ad R.M (fun t => voc R.toRaw k a b e (tag 7) (i t)
      (R.pair (j t) (R.pair (l t) (R.pair (x t) (y t)))))
    rw [edge_eq,R.p]
    exact R.relation e ((R.M.K k).pair di) (dj.pair (dl.pair (dx.pair dy)))

#print axioms transfer
end Uniform
end
end R5KZero
