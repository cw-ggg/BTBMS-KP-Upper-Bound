import R5KClosureTree

/-! Uniform primitive recursive bounded tables for nested KB tests.
The lookup calculation follows OneYTruth.OmegaPTO.FormulaFair
(Phyrion1343/WO-PTO-Lean, Apache-2.0). -/
set_option autoImplicit false
namespace R5KClosure
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA Geo Nat.Partrec
open scoped Classical
noncomputable section
variable {A : Type} [Primcodable A] {x y n : A → ℕ}

theorem bounded {P : A → ℕ → Prop} (k : Primrec n)
    (h : PrimrecPred (fun z : ℕ × A => P z.2 z.1)) :
    PrimrecPred (fun a => ∀ i, i < n a → P a i) := by
  have t : PrimrecRel (fun i a => P a i) := h
  exact (t.forall_mem_list.comp (Primrec.list_range.comp k) Primrec.id).of_eq fun _ => by simp

theorem left_pr (h : Primrec x) : Primrec (fun a => lab (x a)) :=
  Primrec.fst.comp (Primrec.unpair.comp h)

theorem right_pr (h : Primrec x) : Primrec (fun a => (x a).unpair.2) :=
  Primrec.snd.comp (Primrec.unpair.comp h)

def tail (a : ℕ) : ℕ → ℕ := Nat.rec a (fun _ b => b.unpair.2)

theorem digit_eq (a i : ℕ) : digit a i = lab (tail a.unpair.2 i) := by
  change Raw.standardModel.lookup (Nat.pair a.unpair.2 i) = _
  generalize a.unpair.2 = u
  let R := Raw.standardModel
  let c : Code := .prec .id (.comp .right (.comp .right .right))
  have h : R.run c (Nat.pair u i) (tail u i) := by
    induction i with
    | zero =>
      apply (R.prec_zero _ _ _ _).mpr
      change u ∈ Code.id.eval u
      rw [Code.eval_id];exact Part.mem_some _
    | succ i ih =>
      apply (R.prec_succ _ _ _ _ _).mpr
      refine ⟨_,ih,(R.comp_eq _ _ _ _).mpr ⟨_,?_,(R.right_eq _ _).mpr rfl⟩⟩
      exact (R.comp_eq _ _ _ _).mpr
        ⟨_,(R.right_eq _ _).mpr (R.right_pair _ _).symm,(R.right_eq _ _).mpr (R.right_pair _ _).symm⟩
  apply Eq.symm
  apply (R.lookup_graph _ _).mp
  apply (R.graph _ _ _).mpr
  exact (R.comp_eq _ _ _ _).mpr ⟨_,h,(R.left_eq _ _).mpr rfl⟩

theorem digit_pr (h : Primrec x) (k : Primrec n) : Primrec (fun a => digit (x a) (n a)) := by
  simp_rw [digit_eq]
  have r : Primrec₂ (fun (_ : A) (t : ℕ × ℕ) => t.2.unpair.2) := Primrec₂.mk (right_pr (Primrec.snd.comp Primrec.snd))
  exact left_pr (Primrec.nat_rec' k (right_pr h) r)

theorem small (a i : ℕ) : lab (digit a i) ≤ a := by
  have h : tail a.unpair.2 i ≤ a := by
    induction i with
    | zero => exact Nat.unpair_right_le a
    | succ i ih => exact (Nat.unpair_right_le (tail a.unpair.2 i)).trans ih
  rw [digit_eq]
  exact (Nat.unpair_left_le _).trans ((Nat.unpair_left_le _).trans h)

theorem agree_pr (u : Primrec x) (v : Primrec y) (k : Primrec n) :
    PrimrecPred (fun a => ∀ i, i < n a → digit (x a) i = digit (y a) i) := by
  apply bounded k
  exact Primrec.eq.comp (digit_pr (u.comp Primrec.snd) Primrec.fst)
    (digit_pr (v.comp Primrec.snd) Primrec.fst)

theorem kb_pr {p : A → ℕ → Prop} (u : Primrec x) (v : Primrec y)
    (hx : PrimrecPred (fun a => p a (x a))) (hy : PrimrecPred (fun a => p a (y a))) :
    PrimrecPred (fun a => GuardKB.Lt (p a) len digit (x a) (y a)) := by
  have r : PrimrecPred (fun a => ∃ i, i < len (x a) ∧ i < len (y a) ∧
      (∀ j, j < i → digit (x a) j = digit (y a) j) ∧ digit (x a) i < digit (y a) i) := by
    have f := u.comp (Primrec.snd (α:=ℕ))
    have g := v.comp (Primrec.snd (α:=ℕ))
    have s := (Primrec.nat_lt.comp Primrec.fst (left_pr g)).and
      ((agree_pr f g Primrec.fst).and (Primrec.nat_lt.comp (digit_pr f Primrec.fst)
        (digit_pr g Primrec.fst)))
    exact (bounded (P:=fun a i => ¬(i < len (y a) ∧
      (∀ j, j < i → digit (x a) j = digit (y a) j) ∧ digit (x a) i < digit (y a) i))
      (left_pr u) s.not).not.of_eq fun _ => by simp [show len = lab from rfl]
  exact (hx.not.and (hy.or (Primrec.nat_lt.comp u v))).or (hx.and (hy.and
    (r.or ((agree_pr u v (left_pr v)).and ((Primrec.nat_lt.comp (left_pr v) (left_pr u)).or
      ((Primrec.eq.comp (left_pr u) (left_pr v)).and (Primrec.nat_lt.comp u v)))))))

theorem valid_pr {e : A → Rel} (u : Primrec x)
    (h : PrimrecPred (fun z : ℕ × A => e z.2 (digit (x z.2) (z.1+1)) (digit (x z.2) z.1))) :
    PrimrecPred (fun a => valid (e a) (x a)) := by
  have v := (Primrec.nat_lt.comp (Primrec.succ.comp Primrec.fst)
    ((left_pr u).comp Primrec.snd)).not.or h
  apply (bounded (P:=fun a i => ¬i+1 < len (x a) ∨ e a (digit (x a) (i+1)) (digit (x a) i))
    (left_pr u) v).of_eq
  intro a
  rw [show lab = len from rfl]
  exact ⟨fun t i l => (t i (by omega)).resolve_left (not_not.mpr l),
    fun t i _ => or_iff_not_imp_left.mpr fun l => t _ (not_not.mp l)⟩

variable (B : Presentation)
/-- Left projection is the label. The right projection carries a successful
time bound and a free copy number. -/
def cert (a b : ℕ) := Code.evaln (lab a.unpair.2) B.index (Nat.pair (lab a) (lab b)) = some 1

def edge : ℕ → Rel := Nat.rec (cert B) (fun _ e a b => tree e (lab a) (lab b))

theorem edge_succ (n : ℕ) : edge B (n+1) = fun a b => tree (edge B n) (lab a) (lab b) := rfl

def flags (n x : ℕ) := valid (edge B n) x

def table (b n : ℕ) := (List.range (b+1)).map (fun x => decide (flags B n x))

def read (t : List Bool) (x : ℕ) := t.getD x false = true

def liftEdge (t : List Bool) (a b : ℕ) := GuardKB.Lt (read t) len digit (lab a) (lab b)

theorem read_eq {x b : ℕ} (h : x ≤ b) (n : ℕ) : read (table B b n) x ↔ flags B n x := by
  rw [read,table,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (by omega)]
  simp

/-- All projected labels of a node below the bound already occur in the
previous bounded table, even when the input level varies. -/
theorem table_succ (b n : ℕ) : table B b (n+1) =
    (List.range (b+1)).map (fun x => decide (valid (liftEdge (table B b n)) x)) := by
  apply List.map_congr_left
  intro x hx
  have h := Nat.le_of_lt_succ (List.mem_range.mp hx)
  have e (i) : read (table B b n) (lab (digit x i)) ↔ valid (edge B n) (lab (digit x i)) :=
    read_eq B ((small x i).trans h) n
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,decide_eq_true_eq]
  simp only [flags,valid,edge_succ,liftEdge,tree,GuardKB.Lt,e]

theorem cert_pr : PrimrecRel (cert B) := by
  have i := Primrec.fst (α:=ℕ) (β:=ℕ)
  have j := Primrec.snd (α:=ℕ) (β:=ℕ)
  have z := ((left_pr (right_pr i)).pair (Primrec.const B.index)).pair
    (Primrec₂.natPair.comp (left_pr i) (left_pr j))
  exact Primrec.eq.comp (Code.primrec_evaln.comp z) (Primrec.const (some 1))

set_option maxHeartbeats 700000 in
theorem table_pr : Primrec₂ (table B) := by
  let f := fun b (p : ℕ × List Bool) =>
    (List.range (b+1)).map (fun x => decide (valid (liftEdge p.2) x))
  have a : Primrec (fun b => table B b 0) := by
    apply Primrec.list_map (Primrec.list_range.comp Primrec.succ)
    apply Primrec₂.mk
    apply PrimrecPred.decide
    apply valid_pr (e:=fun _ => cert B) Primrec.snd
    have z := Primrec.snd.comp (Primrec.snd (α:=ℕ) (β:=ℕ × ℕ))
    have i := digit_pr z (Primrec.succ.comp Primrec.fst)
    have j := digit_pr z Primrec.fst
    exact (cert_pr B).comp i j
  have g : Primrec₂ f := by
    apply Primrec₂.mk
    apply Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
    apply Primrec₂.mk
    apply PrimrecPred.decide
    apply valid_pr (e:=fun z : (ℕ × ℕ × List Bool) × ℕ => liftEdge z.1.2.2) Primrec.snd
    let J := ℕ × ((ℕ × ℕ × List Bool) × ℕ)
    have z : Primrec (fun a : J => a.2.2) := Primrec.snd.comp Primrec.snd
    have t : Primrec (fun a : J => a.2.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    apply kb_pr (p:=fun a : J => read a.2.1.2.2)
      (left_pr (digit_pr z (Primrec.succ.comp Primrec.fst))) (left_pr (digit_pr z Primrec.fst))
    · exact Primrec.eq.comp ((Primrec.list_getD false).comp t
        (left_pr (digit_pr z (Primrec.succ.comp Primrec.fst)))) (Primrec.const true)
    exact Primrec.eq.comp ((Primrec.list_getD false).comp t (left_pr (digit_pr z Primrec.fst)))
      (Primrec.const true)
  apply (Primrec.nat_rec a g).of_eq
  intro b n
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun t => f b (n,t)) ih).trans (table_succ B b n).symm

theorem flags_pr : PrimrecRel (flags B) := by
  have a := (Primrec.list_getD false).comp ((table_pr B).comp Primrec.snd Primrec.fst) Primrec.snd
  exact (Primrec.eq.comp a (Primrec.const true)).of_eq fun _ => read_eq B le_rfl _

def sum (x y : ℕ) := lab x < lab y ∨ lab x = lab y ∧
  tree (edge B (lab x)) x.unpair.2 y.unpair.2

theorem sum_pr : PrimrecRel (sum B) := by
  have x := Primrec.fst (α:=ℕ) (β:=ℕ)
  have y := Primrec.snd (α:=ℕ) (β:=ℕ)
  exact (Primrec.nat_lt.comp (left_pr x) (left_pr y)).or
    ((Primrec.eq.comp (left_pr x) (left_pr y)).and
    (kb_pr (p:=fun z : ℕ × ℕ => flags B (lab z.1)) (right_pr x) (right_pr y)
      ((flags_pr B).comp (left_pr x) (right_pr x)) ((flags_pr B).comp (left_pr x) (right_pr y))))
end
end R5KClosure
