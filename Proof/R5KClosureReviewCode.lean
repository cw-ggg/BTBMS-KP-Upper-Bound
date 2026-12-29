import R5KClosureWindow

/-! 表的位置是层号与节点的配对码。 -/
set_option autoImplicit false
namespace R5KClosureReview
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Geo R5KClosure
open scoped Classical
noncomputable section
variable (B C : Presentation)

abbrev val (x : ℕ) := x.unpair.2
abbrev pack (a : ℕ) := Nat.pair (val (lab a)) (val a)

def testEdge (p : ℕ → Prop) (k a b : ℕ) :=
  let x := lab a
  let y := lab b
  let j := lab x
  j = lab y ∧ ((j = k ∧ cert B (pack a) (pack b)) ∨
    (j ≠ k ∧ C.lt j k ∧ GuardKB.Lt (fun z => p (Nat.pair j z)) len digit (val x) (val y)))

def step (n : ℕ) (t : List Bool) := t ++ [decide (valid (testEdge B C (R5KClosure.read t) (lab n)) (val n))]

def tab : ℕ → List Bool := Nat.rec [] (step B C)
def bit (n : ℕ) := R5KClosure.read (tab B C (n+1)) n
def edges := testEdge B C (bit B C)
def ok (k x : ℕ) := bit B C (Nat.pair k x)
abbrev line (k : ℕ) := GuardKB.Lt (ok B C k) len digit

theorem size (n : ℕ) : (tab B C n).length = n := by
  induction n with
  | zero => rfl
  | succ n h => change (step B C n (tab B C n)).length = _;simp [step,h]

theorem stable {n i : ℕ} (h : i < n) : R5KClosure.read (tab B C n) i ↔ bit B C i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with l|rfl
    · change R5KClosure.read (step B C n (tab B C n)) i ↔ _
      unfold step R5KClosure.read
      rw [List.getD_append _ _ _ _ (by rw [size];exact l)]
      exact ih l
    rfl

theorem smaller (x i : ℕ) (h : 0 < len x) : lab (digit x i) < x := by
  have r : tail (val x) i ≤ val x := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (Nat.unpair_right_le _).trans ih
  have u := (Nat.right_le_pair 0 (val x)).trans_lt (Nat.pair_lt_pair_left (val x) h)
  change val x < Nat.pair x.unpair.1 x.unpair.2 at u
  rw [Nat.pair_unpair] at u
  rw [digit_eq]
  exact (Nat.unpair_left_le _).trans_lt ((Nat.unpair_left_le _).trans_lt (r.trans_lt u))

theorem local_eq {a b n : ℕ} (ha : lab a < n) (hb : lab b < n) (k : ℕ) :
    testEdge B C (R5KClosure.read (tab B C n)) k a b ↔ edges B C k a b := by
  unfold edges testEdge
  dsimp only
  apply and_congr_right
  intro eq
  have e : Nat.pair (lab (lab a)) (val (lab b)) = lab b := by rw [eq];exact Nat.pair_unpair _
  have f : Nat.pair (lab (lab a)) (val (lab a)) = lab a := Nat.pair_unpair _
  simp only [GuardKB.Lt,e,f,stable B C ha,stable B C hb]

theorem ok_iff (k x : ℕ) : ok B C k x ↔ valid (edges B C k) x := by
  let n := Nat.pair k x
  change R5KClosure.read (step B C n (tab B C n)) n ↔ _
  rw [R5KClosure.read,step,List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [size]),size,
    Nat.sub_self,List.getElem?_cons_zero,Option.getD_some,decide_eq_true_eq]
  rw [show lab n = k by simp [lab,n],show val n = x by simp [val,n]]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro h
  have l (j) := (smaller x j (by omega)).trans_le (Nat.right_le_pair k x)
  exact local_eq B C (l _) (l _) _

theorem line_eq (k : ℕ) : line B C k = tree (edges B C k) := by
  rw [line,show ok B C k = valid (edges B C k) from funext fun x => propext (ok_iff B C k x)]

variable {A : Type} [Primcodable A] {a b k : A → ℕ} {t : A → List Bool}

theorem edge_pr (c : PrimrecRel C.lt) (u : Primrec a) (v : Primrec b) (w : Primrec k)
    (r : Primrec t) : PrimrecPred (fun z => testEdge B C (R5KClosure.read (t z)) (k z) (a z) (b z)) := by
  have j := left_pr (left_pr u)
  have i := left_pr (left_pr v)
  have x := right_pr (left_pr u)
  have y := right_pr (left_pr v)
  have q := (cert_pr B).comp (Primrec₂.natPair.comp x (right_pr u)) (Primrec₂.natPair.comp y (right_pr v))
  have s := kb_pr (p:=fun z m => R5KClosure.read (t z) (Nat.pair (lab (lab (a z))) m)) x y
    (Primrec.eq.comp ((Primrec.list_getD false).comp r (Primrec₂.natPair.comp j x)) (Primrec.const true))
    (Primrec.eq.comp ((Primrec.list_getD false).comp r (Primrec₂.natPair.comp j y)) (Primrec.const true))
  exact (Primrec.eq.comp j i).and (((Primrec.eq.comp j w).and q).or
    ((Primrec.eq.comp j w).not.and ((c.comp j w).and s)))

theorem tab_pr (c : PrimrecRel C.lt) : Primrec (tab B C) := by
  have g : Primrec₂ (fun (_ : ℕ) (z : ℕ × List Bool) => step B C z.1 z.2) := by
    apply Primrec₂.mk
    apply Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
    apply Primrec.list_cons.comp _ (Primrec.const [])
    apply PrimrecPred.decide
    have i := Primrec.fst.comp (Primrec.snd (α:=ℕ) (β:=ℕ × List Bool))
    apply valid_pr (e:=fun z => testEdge B C (R5KClosure.read z.2.2) (lab z.2.1)) (right_pr i)
    have x := (right_pr i).comp (Primrec.snd (α:=ℕ))
    exact edge_pr B C c (digit_pr x (Primrec.succ.comp Primrec.fst)) (digit_pr x Primrec.fst)
      ((left_pr i).comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact Primrec.nat_rec' Primrec.id (Primrec.const []) g

theorem ok_pr (c : PrimrecRel C.lt) : PrimrecRel (ok B C) := by
  have x := Primrec₂.natPair.comp Primrec.fst Primrec.snd
  exact Primrec.eq.comp ((Primrec.list_getD false).comp ((tab_pr B C c).comp (Primrec.succ.comp x)) x)
    (Primrec.const true)

def total (x y : ℕ) := lab x < lab y ∨ lab x = lab y ∧ line B C (lab x) (val x) (val y)

theorem total_pr (c : PrimrecRel C.lt) : PrimrecRel (total B C) := by
  have x := Primrec.fst (α:=ℕ) (β:=ℕ)
  have y := Primrec.snd (α:=ℕ) (β:=ℕ)
  exact (Primrec.nat_lt.comp (left_pr x) (left_pr y)).or
    ((Primrec.eq.comp (left_pr x) (left_pr y)).and
    (kb_pr (p:=fun z : ℕ × ℕ => ok B C (lab z.1)) (right_pr x) (right_pr y)
      ((ok_pr B C c).comp (left_pr x) (right_pr x)) ((ok_pr B C c).comp (left_pr x) (right_pr y))))
end
end R5KClosureReview
