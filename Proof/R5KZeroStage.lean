import R5KZeroKey

/-! Adapted from OneYTruth.OmegaPTO.FairPR, FairSumPR and FairStagePR,
Phyrion1343/WO-PTO-Lean, Apache-2.0. The arity is now an input. -/
set_option autoImplicit false
namespace R5KZero
open OmegaY OmegaY.PTO Fair Fair.Code Keys OneY.PairPTO
open scoped Classical
variable {A : Type} [Primcodable A] {K : A → ℕ}

theorem cap_pr : Primrec₂ cap := by
  refine (Primrec.nat_rec (g:=fun n (p : ℕ × ℕ) => Source.Schedule.code n p.2)
    (Primrec.const 0) (Primrec₂.mk (Source.Code.primrec_code.comp Primrec.fst
      (Primrec.snd.comp Primrec.snd)))).of_eq ?_
  intro n k
  induction k with
  | zero => rfl
  | succ k h => exact congrArg (Source.Schedule.code n) h

theorem all_pr {r n : A → ℕ} (k : Primrec K) (hr : Primrec r) (hn : Primrec n) :
    Primrec (fun z => Fair.Code.all (K z) (r z) (n z)) := by
  unfold Fair.Code.all
  have ix := Primrec.list_range.comp (Primrec.succ.comp (cap_pr.comp hn k))
  apply Primrec.list_flatMap (Primrec.list_range.comp hr)
  apply Primrec₂.mk
  apply Primrec.list_flatMap (ix.comp Primrec.fst)
  apply Primrec₂.mk
  apply Primrec.list_flatMap (Primrec.list_range.comp (hn.comp (Primrec.fst.comp Primrec.fst)))
  apply Primrec₂.mk
  apply Primrec.list_map (Primrec.list_range.comp (hn.comp (Primrec.fst.comp
    (Primrec.fst.comp Primrec.fst))))
  apply Primrec₂.mk
  exact (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
    ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))

theorem lookup_pr (k : Primrec K) {D : A → Data} {i x y : A → Nat} {q : ∀ a, Key (K a) Nat}
    (h : Primrec D) (j : Primrec i) (t : Coordinates q) (a : Primrec x) (b : Primrec y) :
    PrimrecPred fun z => lookup (K z) (D z) (i z) (q z) (x z) (y z) := by
  apply pr_exists (Primrec.snd.comp (Primrec.snd.comp h))
  have e : Primrec (fun z : Atom × A => z.1) := Primrec.fst
  have r := Primrec.snd.comp e
  have s := Primrec.snd.comp r
  exact (Primrec.eq.comp (Primrec.fst.comp e) (j.comp Primrec.snd)).and
    (((Coordinates.packed (K ∘ Prod.snd) (Primrec.fst.comp r)).equal (t.pre Primrec.snd) (k.comp Primrec.snd)).and
      ((Primrec.eq.comp (Primrec.fst.comp s) (a.comp Primrec.snd)).and
        (Primrec.eq.comp (Primrec.snd.comp s) (b.comp Primrec.snd))))

theorem enabled_pr (k : Primrec K) {D : A → Data} {i x y : A → Nat} {q : ∀ a, Key (K a) Nat}
    (h : Primrec D) (j : Primrec i) (t : Coordinates q) (a : Primrec x) (b : Primrec y) :
    PrimrecPred fun z => enabled (K z) (D z) (i z) (q z) (x z) (y z) := by
  have n := Primrec.fst.comp h
  exact (Primrec.nat_lt.comp a n).and ((Primrec.nat_lt.comp b n).and
    ((t.support k n).and
      (lookup_pr k h j (t.map (u:=fun z => pos (D z)) (Primrec₂.mk (pr_pos.comp (h.comp Primrec.fst) Primrec.snd)))
        (pr_pos.comp h a) (pr_pos.comp h b))))

theorem emits_pr (k : Primrec K) {i c u j x y : A → Nat} {q v : ∀ a, Key (K a) Nat} {w : A → Atom}
    (hi : Primrec i) (hq : Coordinates q) (hc : Primrec c) (hu : Primrec u)
    (hw : Primrec w) (hj : Primrec j) (hv : Coordinates v) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred fun z => emits (i z) (q z) (c z) (u z) (w z) (j z) (v z) (x z) (y z) := by
  have t := Coordinates.packed K (Primrec.fst.comp (Primrec.snd.comp hw))
  have pair := Primrec.snd.comp (Primrec.snd.comp hw)
  have a := Primrec.fst.comp pair
  have b := Primrec.snd.comp pair
  have early := (Primrec.nat_lt.comp hj hi).or
    ((Primrec.eq.comp hj hi).and (t.lt hq k))
  have mv := t.map (u:=fun z => old (c z) (u z)) (Primrec₂.mk (pr_old (hc.comp Primrec.fst)
    (hu.comp Primrec.fst) Primrec.snd))
  have le := hv.le t k
  have keep := (Primrec.eq.comp hx (pr_old hc hu a)).and
    ((Primrec.eq.comp hy (pr_old hc hu b)).and (hv.le mv k))
  have copy := (Primrec.eq.comp hx a).and ((Primrec.eq.comp hy b).and
    ((Primrec.nat_lt.comp b hu).and le))
  have ret := (Primrec.eq.comp hx a).and ((Primrec.eq.comp hy (pr_old hc hu hc)).and
    ((Primrec.eq.comp b hu).and (early.and le)))
  exact (Primrec.eq.comp (Primrec.fst.comp hw) hj).and (keep.or (copy.or ret))

theorem update_pr (k : Primrec K) {D : A → Data} {i c u j x y : A → Nat} {q v : ∀ a, Key (K a) Nat}
    (h : Primrec D) (hi : Primrec i) (hq : Coordinates q) (hc : Primrec c) (hu : Primrec u)
    (hj : Primrec j) (hv : Coordinates v) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred fun z => update (D z) (i z) (q z) (c z) (u z) (j z) (v z) (x z) (y z) := by
  apply (hv.fits k hx).and
  apply pr_exists (Primrec.snd.comp (Primrec.snd.comp h))
  exact emits_pr (k.comp Primrec.snd) (hi.comp Primrec.snd) (hq.pre Primrec.snd) (hc.comp Primrec.snd)
    (hu.comp Primrec.snd) Primrec.fst (hj.comp Primrec.snd) (hv.pre Primrec.snd)
    (hx.comp Primrec.snd) (hy.comp Primrec.snd)

theorem store_pr (k : Primrec K) {r n : A → Nat} {f : A → Nat → Nat} {M : ∀ a, Facts (K a)}
    (hr : Primrec r) (hn : Primrec n) (hf : Primrec₂ f)
    (p : PrimrecPred (fun x : Atom × A => trueAt (M x.2) x.1)) :
    Primrec fun z => store (r z) (n z) (f z) (M z) := by
  have q : PrimrecRel (fun a z => trueAt (M z) a) := p
  exact hn.pair ((Sparse.Code.primrec_tab hn hf).pair
    (q.listFilter.comp (all_pr k hr hn) Primrec.id))

theorem apply_pr (k : Primrec K) {r i x y : A → Nat} {q : ∀ a, Key (K a) Nat} {D : A → Data}
    (hr : Primrec r) (h : Primrec D) (hi : Primrec i) (t : Coordinates q) (a : Primrec x)
    (b : Primrec y) :
    Primrec fun z => applyMove (r z) (D z) (i z) (q z) (x z) (y z) := by
  have c := pr_pos.comp h a
  have u := pr_pos.comp h b
  have p := t.map (u:=fun z => pos (D z)) (Primrec₂.mk (pr_pos.comp (h.comp Primrec.fst) Primrec.snd))
  unfold applyMove
  apply store_pr k hr (Primrec.nat_add.comp (Primrec.fst.comp h) (Primrec.nat_sub.comp u c))
    (Primrec₂.mk (pr_insert (h.comp Primrec.fst) (c.comp Primrec.fst) (u.comp Primrec.fst)
      Primrec.snd))
  have w : Primrec (fun z : Atom × A => z.1) := Primrec.fst
  have m := Primrec.snd.comp w
  have l := Primrec.snd.comp m
  exact update_pr (k.comp Primrec.snd) (h.comp Primrec.snd) (hi.comp Primrec.snd) (p.pre Primrec.snd)
    (c.comp Primrec.snd) (u.comp Primrec.snd) (Primrec.fst.comp w)
    (Coordinates.packed (K ∘ Prod.snd) (Primrec.fst.comp m)) (Primrec.fst.comp l) (Primrec.snd.comp l)

theorem initial_pr : Primrec (fun k => data (start k 1)) := by
  apply store_pr (K:=id) Primrec.id (r:=fun _ => 1) (n:=fun _ => 2) (f:=fun _ => id)
    (M:=fun k => seed k 1) (Primrec.const _) (Primrec.const _) Primrec₂.right
  have a : Primrec (fun z : Atom × ℕ => z.1) := Primrec.fst
  have b := Primrec.snd.comp a
  have c := Primrec.snd.comp b
  have t := Coordinates.packed Prod.snd (Primrec.fst.comp b)
  exact (Primrec.nat_lt.comp (Primrec.fst.comp a) (Primrec.const 1)).and
    ((t.fits Primrec.snd (Primrec.fst.comp c)).and
      ((Primrec.eq.comp (Primrec.fst.comp c) (Primrec.const 0)).and
        (Primrec.eq.comp (Primrec.snd.comp c) (Primrec.const 1))))

theorem advance_pr : Primrec₂ (fun k (p : ℕ × Data) => advance k 0 p.1 p.2) := by
  have a := Source.Code.primrec_schedule.comp
    (show Primrec (fun z : ℕ × ℕ × Data => z.2.1) from Primrec.fst.comp Primrec.snd)
  have b := Primrec.snd.comp a
  have c := Primrec.snd.comp b
  have h := Primrec.snd.comp (Primrec.snd : Primrec (fun z : ℕ × ℕ × Data => z.2))
  have i := Primrec.fst.comp a
  have t := Coordinates.packed Prod.fst (Primrec.fst.comp b)
  have x := Primrec.fst.comp c
  have y := Primrec.snd.comp c
  exact Primrec₂.mk (Primrec.ite (enabled_pr Primrec.fst h i t x y)
    (apply_pr Primrec.fst (Primrec.const 1) h i t x y)
    (apply_pr Primrec.fst (Primrec.const 1) h (Primrec.const 0)
      (Coordinates.highKey _) (Primrec.const 0) (Primrec.const 1)))

theorem stages_pr : Primrec₂ (fun k t => data (atTime k 0 t)) := by
  refine (Primrec.nat_rec initial_pr advance_pr).of_eq ?_
  intro k t
  induction t with
  | zero => rfl
  | succ t ih =>
    change advance k 0 t (Nat.rec (motive:=fun _ => Data)
      (data (start k 1)) (advance k 0) t) = _
    rw [ih]
    exact execute_eq (run k 0 t) (Source.schedule t)
theorem cut_pr : Primrec₂ (fun k m => (event k 0 m).c) := by
  have a := Source.Code.primrec_schedule.comp (Primrec.snd (α:=ℕ) (β:=ℕ))
  have i := Primrec.fst.comp a
  have v := Coordinates.packed Prod.fst (Primrec.fst.comp (Primrec.snd.comp a))
  have x := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp a))
  have y := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp a))
  have s := stages_pr.comp Primrec.fst Primrec.snd
  have p := enabled_pr Primrec.fst s i v x y
  apply Primrec₂.mk
  refine (Primrec.ite p (pr_pos.comp s x) (pr_pos.comp s (Primrec.const 0))).of_eq ?_
  rintro ⟨k,m⟩
  let z := Source.schedule m
  change (if enabled k (data (atTime k 0 m)) z.k (unpack k z.p) z.c z.u then
    pos (data (atTime k 0 m)) z.c else pos (data (atTime k 0 m)) 0) = _
  rw [if_congr enabled_data rfl rfl]
  unfold event choose
  split
  · next h => exact pos_data h.1
  · exact pos_data (run k 0 m).pulse.1

theorem physical_pr {t x : A → ℕ} (k : Primrec K) (m : Primrec t) (h : Primrec x) :
    Primrec (fun a => (atTime (K a) 0 (t a)).pos (x a)) := by
  have s := stages_pr.comp k m
  have prev := Primrec.nat_sub.comp m (Primrec.const 1)
  have u := cut_pr.comp k prev
  have v := Primrec.fst.comp (stages_pr.comp k prev)
  refine (Primrec.ite (Primrec.nat_lt.comp h (Primrec.fst.comp s))
    (pr_pos.comp s h) (Primrec.ite (Primrec.eq.comp m (Primrec.const 0)) h
      (Primrec.nat_add.comp u (Primrec.nat_sub.comp h v)))).of_eq ?_
  intro a
  by_cases l : x a < (atTime (K a) 0 (t a)).n
  · exact (if_pos l).trans (pos_data l)
  rw [if_neg (show ¬ x a < (data (atTime (K a) 0 (t a))).1 from l)]
  cases e : t a with
  | zero => rfl
  | succ m =>
    rw [e] at l
    have z : ¬ x a < (atTime (K a) 0 m).n := fun b => l (b.trans (event _ _ _).grows)
    exact (if_neg (Nat.succ_ne_zero m)).trans (if_neg z).symm

theorem edge_pr {t i p x y : A → ℕ} (k : Primrec K) (ht : Primrec t) (hi : Primrec i)
    (hp : Primrec p) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred (fun a => (Sentence.Local.stages (K a) 0).edge (t a) (i a) (p a) (x a) (y a)) :=
  (lookup_pr k (stages_pr.comp k ht) hi (Coordinates.numeric K hp) hx hy).of_eq
    (by intro a;rw [read_eq];rfl)

theorem order_pr {x y : A → ℕ} (k : Primrec K) (hx : Primrec x) (hy : Primrec y) :
    PrimrecPred fun a => Fair.Lt (K a) 0 (x a) (y a) := by
  have m := Primrec.nat_max.comp hx hy
  exact (Primrec.nat_lt.comp (physical_pr k m hx) (physical_pr k m hy)).of_eq
    (fun _ => (lt_iff _ _ _ _).symm)

#print axioms order_pr
#print axioms edge_pr
end R5KZero
