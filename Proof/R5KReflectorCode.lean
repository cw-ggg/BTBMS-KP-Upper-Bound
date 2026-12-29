import R5KReflectorRead

/-! 允许集参数下的列码和合法性裁剪。保持原有的数域及列运算。 -/
set_option autoImplicit false
namespace R5KReflector
open OneY.PairPTO.ACA Geo Raw Second Transfer OmegaY.PTO.Sentence R5KZero
noncomputable section
variable {N X : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop}
  {D : (N → Prop) → Prop} (R : RawModel W) (e : N ≃ X)

/-- 对每个额外实数参数单独取得算术结构，不要求所有实数在旧 M 中可定义。 -/
theorem relative (m : ModelOf numberTruth W D) {P : N → Prop} (h : D P) :
    ∃ M : Model N, M.set = Definable W P ∧ M.S = R.M.S ∧ M.atIndex = R.M.atIndex ∧
      M.pair = R.pair ∧ Fn M R.left ∧ Fn M R.right := by
  have lt : Definable₂ W P (· < ·) := R.less ▸ Definable₂.rel W P lessIndex
  have le : Definable₂ W P (· ≤ ·) := fun i j => (lt j i).neg.of_eq (fun _ => not_lt)
  have unary (f : N → N) (i : ℕ) (a : ∀ x y, W i x y ↔ y = f x) :
      W i = (fun x y => f x = y) ∧ DefFn W P f := by
    have v := funext fun x => funext fun y => propext ((a x y).trans eq_comm)
    have d := Definable₂.rel W P i
    rw [v] at d
    exact ⟨v,d⟩
  obtain ⟨l,dl⟩ := unary _ _ R.fst_graph
  obtain ⟨r,dr⟩ := unary _ _ R.snd_graph
  let G : PairGraph W fstIndex sndIndex :=
    ⟨R.pair,R.left,R.right,R.left_pair,R.right_pair,R.pair_unpair,l,r⟩
  have ind : ∀ {p}, Definable W P p → p 0 → (∀ i, p i → p (R.M.S i)) → ∀ i, p i := by
    intro b hb a step
    have ti := m.ti_with h
    rw [R.less] at ti
    apply ti b hb
    intro i ih
    rcases Local.split_num R.M i with rfl | ⟨j,rfl⟩
    · exact a
    · exact step j (ih j (R.M.lt_next j))
  have app : DefFn₂ W P R.M.atIndex := by
    rw [← show (fun x i => R.lookup (R.pair x i)) = R.M.atIndex from
      funext fun x => funext fun i => R.get x i]
    exact G.def_app (unary _ _ R.lookup_graph).2
  have ds : DefFn W P R.M.S := R.s ▸ (unary _ _ R.succ_graph).2
  let ar : DefArithmetic W P := ⟨R.M.S,R.M.zero,R.M.next,ind,ds,le,R.pair,R.left,R.right,
    G.def_pair,dl,dr,R.left_pair,R.right_pair,R.M.atIndex,app,R.M.append⟩
  exact ⟨ar.model,rfl,rfl,rfl,rfl,dl,dr⟩

theorem tabulate (m : ModelOf numberTruth W D) (n : N) (f : I n → X)
    (h : D (fun z => ∃ i : I n, R.left z = i.val ∧ e (R.right z) = f i)) :
    ∃ g, place R.M e n g = f := by
  obtain ⟨M,s,_,get,pair,_,_⟩ := relative R m h
  let G := fun z => ∃ i : I n, R.left z = i.val ∧ e (R.right z) = f i
  have a : Ad M G := by unfold Ad;rw [s];exact Definable.predicate _ _
  let r := fun i v => i < n → G (M.pair i v)
  have b : Bin M r := fun hi hv => (hi.lt (M.K n)).imp (a.subst (hi.pair hv))
  have tot (i : N) : ∃ v, r i v := by
    by_cases l : i < n
    · exact ⟨e.symm (f ⟨i,l⟩),fun _ => ⟨⟨i,l⟩,by rw [pair,R.left_pair],
        by rw [pair,R.right_pair,e.apply_symm_apply]⟩⟩
    exact ⟨0,fun w => (l w).elim⟩
  obtain ⟨v,hv,d⟩ := M.pick b tot
  obtain ⟨g,hg⟩ := M.collect hv n
  refine ⟨g,funext fun i => ?_⟩
  obtain ⟨j,u,w⟩ := d _ i.property
  rw [pair,R.left_pair] at u
  rw [pair,R.right_pair,← show i = j from Subtype.ext u] at w
  rw [place,← get,hg _ i.property,w]

variable [LinearOrder X] {k : N} (T : Key k X → X → X → Prop) {M : Model N}

private theorem either {p q : N → Prop} (a : Ad M p) (b : Ad M q) :
    Ad M (fun i => p i ∨ q i) := (a.neg.imp b).of_eq (fun _ => by tauto)

private theorem test_le (s : M.S = R.M.S) (l : Bin M (fun x y => e x < e y)) :
    Bin M (A R e T).Le := by
  intro x y hx hy
  simp only [Data.Le,zero_eq,succ_eq,lab_eq,← s]
  refine either ((M.K 0).eq hx) ?_
  apply M.ex (p := fun i a => M.S a = x i ∧ (a = y i ∨ e a < e (y i)))
  intro i a hi ha
  exact (ha.succ.eq (hx.comp hi)).and (either (ha.eq (hy.comp hi)) (l ha (hy.comp hi)))

private theorem test_lt (s : M.S = R.M.S) (l : Bin M (fun x y => e x < e y)) :
    Bin M (A R e T).Lt := by
  intro x y hx hy
  simp only [Data.Lt,zero_eq,succ_eq,lab_eq,← s]
  apply M.ex (p := fun i a => M.S a = x i ∧ (0 = y i ∨ ∃ b, M.S b = y i ∧ e a < e b))
  intro i a hi ha
  refine (ha.succ.eq (hx.comp hi)).and (either ((M.K 0).eq (hy.comp hi)) ?_)
  apply M.ex (p := fun j b => M.S b = y (i j) ∧ e (a j) < e b)
  intro j b hj hb
  exact (hb.succ.eq ((hy.comp hi).comp hj)).and (l (ha.comp hj) hb)

private theorem test_fits (s : M.S = R.M.S) (get : M.atIndex = R.M.atIndex)
    (l : Bin M (fun x y => e x < e y)) : Bin M (A R e T).Fits := by
  intro p x hp hx
  simp only [Data.Fits,num_eq,arity_eq,val_eq,← get]
  apply M.all (p := fun z i => i < k → (A R e T).Le (M.atIndex (p z) i) (x z) ∧
    ∀ j, j < i → ¬ (A R e T).Lt (M.atIndex (p z) i) (M.atIndex (p z) j))
  intro z i hz hi
  have q := (hp.comp hz).idx hi
  refine (hi.lt (M.K k)).imp ((test_le R e T s l q (hx.comp hz)).and ?_)
  apply M.all (p := fun w j => j < i w → ¬ (A R e T).Lt (M.atIndex (p (z w)) (i w))
    (M.atIndex (p (z w)) j))
  intro w j hw hj
  exact (hj.lt (hi.comp hw)).imp
    (test_lt R e T s l (q.comp hw) (((hp.comp hz).comp hw).idx hj)).neg

theorem trim (m : ModelOf numberTruth W D) (l : D (labels R e)) (u : D (untrimmed R e T)) :
    D (table R e T) := by
  obtain ⟨P,h,d,a,_⟩ := join (m.transfer (fun _ => False)) m.base l u l
  obtain ⟨M,r,s,get,pair,f,g⟩ := relative R m h
  have L : Ad M (labels R e) := by unfold Ad; rwa [r]
  have U : Ad M (untrimmed R e T) := by unfold Ad; rwa [r]
  have lt : Bin M (fun x y => e x < e y) := by
    intro x y hx hy
    exact (L.subst (hx.pair hy)).of_eq (fun _ => by simp [pair,labels,R.left_pair,R.right_pair])
  have fit := test_fits R e T s get lt (g.comp f) (f.comp g)
  have dT := ((f.comp f).eq (M.K 0)).and (fit.and U)
  apply m.closed h
  rw [← r]
  exact dT.of_eq (fun _ => by simp only [fits_eq,table,untrimmed])

theorem single_of_raw (m : ModelOf numberTruth W D) (p : Positive R.M e T)
    (l : D (labels R e)) (u : D (untrimmed R e T)) (w : Induct D (fun x y => e x < e y)) :
    R5KZero.Single W D k := single R e T p l (trim R e T m l u) w

#print axioms tabulate
#print axioms trim
#print axioms single_of_raw
end
end R5KReflector

namespace R5KReflector
open OneY.PairPTO.ACA Geo OmegaY.PTO.Sentence.Local
variable {N X : Type} [LinearOrder N] [Zero N] {M : Model N} (e : N ≃ X) {k n : N}

/-- 已编码的模板在任意有数码放置上的值仍有数码。 -/
theorem eval_code {t : Template k n} (h : Coded M t) (f : N) :
    ∃ q, key M e k q = eval t (place M e n f) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨q,a⟩ := lift_exists M k f d
  refine ⟨q,funext fun i => ?_⟩
  have u := hd i
  unfold key eval
  generalize t i = w at u ⊢
  cases w using WithTop.recTopCoe with
  | top => rw [← (a _ i.property).1 u.symm,digit_zero,WithTop.map_top]
  | coe j => rw [← (a _ i.property).2 j.val u.symm,digit_succ]; rfl

theorem realize_template [LinearOrder X] {W : ℕ → N → N → Prop} (R : RawModel W)
    (T : Key k X → X → X → Prop) {t : Template k n} (h : Coded R.M t) (f g : N) :
    ∃ p q, key R.M e k p = eval t (place R.M e n f) ∧
      key R.M e k q = eval t (place R.M e n g) ∧ (A R e T).Move n f g p q := by
  obtain ⟨p,u⟩ := eval_code e h f
  obtain ⟨q,v⟩ := eval_code e h g
  exact ⟨p,q,u,v,(move_eq R e T _ _ _ _ _).mpr ⟨t,h,u,v⟩⟩

#print axioms realize_template
end R5KReflector
