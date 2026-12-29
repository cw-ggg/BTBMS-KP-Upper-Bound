import R5KUBTree

/-! 二元关系无须线性。数域只搬运算术语句，归纳须对模型本身的实数检验。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace R5KUB
open OneY.PairPTO OneY.PairPTO.ACA Calibration Geo Second Transfer
open Nat.Partrec (Code)
open scoped Classical
variable {N : Type} {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}
variable {k l : ℕ} {r : ACA.Rel}

/-- 沿可计算的保边函数拉回归纳。沿用 R5KGProvRank 上的纤维全称量化。 -/
theorem pull [Nonempty N] (t : ModelOf numberTruth W D) {f : ℕ → ℕ} (c : Primrec f)
    (d : ∀ x y, standard k x y → standard l (f x) (f y))
    (u : Induct D (W l)) : Induct D (W k) := by
  obtain ⟨b,e⟩ := standard_names (fun i j => f i = j)
    (Primrec.eq.comp (c.comp Primrec.fst) Primrec.snd).computablePred.to_re
  intro Y hy prog x
  have h := t.transfer Y
  obtain ⟨g,v⟩ := h.function e
  let φ := all' 0 (all' 1 (all' 2 (all' 3 (arr (.rel k 0 1)
    (arr (.rel b 0 2) (arr (.rel b 1 3) (.rel l 2 3)))))))
  have law := h.truth φ (by simp [φ,all',arr,Fml.Pure]) (by
    simp [φ,real_all,real_arr,Fml.Real,e]; exact d) (fun _ => x)
  simp [φ,real_all,real_arr,Fml.Real,v] at law
  obtain ⟨O,ord,z,su,pred⟩ := (OmegaY.PTO.Sentence.raw_of_truth t).raw
  obtain ⟨o,zero,R,eq⟩ := RawModel.of_raw O ord z su pred (t.ti_with hy)
  have y : Ad R.M Y := by rw [Ad,eq]; exact Definable.predicate _ _
  have good : Ad R.M (fun i => ∀ j, W b j i → Y j) :=
    R.M.all (p:=fun i j => W b j i → Y j) fun a m => (R.relation b m a).imp (y.subst m)
  rw [Ad,eq,v] at good
  apply u _ (t.closed hy good) _ (g x) x rfl
  intro i ih j p
  exact prog j fun a q => ih (g a) (p ▸ law a j q) a rfl

theorem plain (d : PrimrecRel r) : ∃ c : Code, NoSearch c ∧ standard (indexOf c) = r := by
  obtain ⟨c,h,e⟩ := compile_test (d.comp (R5KClosure.left_pr Primrec.id) (R5KClosure.right_pr Primrec.id))
  refine ⟨c,h,funext fun x => funext fun y => propext ?_⟩
  rw [Raw.standard_test_code,e,Part.mem_some_iff]
  by_cases p : r x y <;> simp [R5KClosure.lab,p]

def chain (k : ℕ) : Raw.Pred := fun {_} _ _ {W} R x => ∀ i, R.S i < Raw.len R x →
  W k (Raw.digit R x (R.S i)) (Raw.digit R x i)

theorem chain_pr {c : Code} (h : NoSearch c) : Raw.PRPred (chain (indexOf c)) := by
  have a := Raw.PR.id.left
  have i := Raw.PR.id.right
  have rel := (a.digit i.succ).rel (a.digit i) h
  refine (((i.succ.lt a.len).imp rel).allBound Raw.PR.id.len).of_iff ?_
  intro N l z W R x
  simp only [R.left_pair,R.right_pair,chain]
  constructor
  · intro t j hj
    have jl : j < R.S j := by rw [R.s]; exact R.M.lt_next _
    exact t j (jl.trans hj) hj
  · exact fun t j _ => t j

theorem linearize {c : Code} (ns : NoSearch c) (e : standard (indexOf c) = r)
    (w : IsWellOrder ℕ (R5KClosure.tree r)) :
    ∃ T : Presentation, NoSearch T.index ∧ T.lt = R5KClosure.tree r ∧
    ∀ {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W),
      TI R.M (W (indexOf c)) → TI R.M (W (indexOf T.index)) := by
  subst r
  obtain ⟨d,h,a⟩ := Raw.kb_pr (chain_pr ns)
  let k := indexOf c
  have spec {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}
      (R : RawModel W) (x y : N) : R.run (Raw.bit d) (R.pair x y) R.one ↔
      GuardKB.Lt (chain k R) (Raw.len R) (Raw.digit R) x y := by
    simp only [R.bit_iff d h,a,R.left_pair,R.right_pair,k]
  have run (x y : ℕ) : (Raw.bit d).eval (Nat.pair x y) =
      Part.some (if R5KClosure.tree (standard k) x y then 1 else 0) := by
    let R := RawModel.standardModel
    apply Part.eq_some_iff.mpr
    split
    · next m => exact (spec R x y).mpr m
    · next m => exact (R.bit_output d h (R.pair x y)).resolve_right (mt (spec R x y).mp m)
  refine ⟨⟨Raw.bit d,R5KClosure.tree (standard k),run,w⟩,Raw.bit_noSearch h,rfl,?_⟩
  intro N lo ze W R u
  change TI R.M (W (indexOf (Raw.bit d)))
  rw [show W (indexOf (Raw.bit d)) = GuardKB.Lt (chain k R) (Raw.len R) (Raw.digit R) from
    funext fun x => funext fun y => propext ((R.test _ _ _).trans (spec R x y))]
  apply GuardKB.of_noPath (Raw.admissible R (chain_pr ns)) (Raw.len_fn R)
    (fun a b => Raw.digit_fn R a b)
  rintro ⟨g,dg,f⟩
  apply u.wo
  refine ⟨g,dg,fun i => ?_⟩
  obtain ⟨x,v,l,q⟩ := f (R.M.S (R.M.S i))
  have b := R.M.lt_next (R.M.S i)
  have s := v i (by rw [R.s]; exact b.trans_le l)
  rw [R.s,q _ b,q _ ((R.M.lt_next _).trans b)] at s
  exact s

end R5KUB
