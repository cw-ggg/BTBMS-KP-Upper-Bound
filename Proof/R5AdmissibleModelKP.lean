import R5AdmissibleModelCodes

/-! `v` 存参数，追加 `x,y` 两个槽。对一元实例固定第二个槽。
归纳遍历全部内部公式码，分离和收集只遍历有界码。 -/
namespace R5AdmissibleModel
open GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth Formula
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {a d t f v : U}

def Args (V : Relation U) (d f v : U) : Prop :=
  Mem V v d ∧ ∃ n m k, Graph.OnDomain V v n ∧ Check.Succ V n m ∧ Check.Succ V m k ∧ Well V f k

def ReadTwo (V : Relation U) (d t f v x y : U) : Prop :=
  ∃ u, Mem V u d ∧ Val.Append V v x u ∧
    ∃ w, Mem V w d ∧ Val.Append V u y w ∧ Graph.Entry V t f w

def Schemes (V : Relation U) (a d t : U) : Prop :=
  ∀ f v, Args V d f v →
    let P := fun x y : Inside V a => ReadTwo V d t f v x.val y.val
    (∀ y, Schema.Inducts (inner V a) (fun x => P x y)) ∧
    (SmallCode V f → ∀ b,
      (∀ y, Separated (inner V a) b (fun x => P x y)) ∧
      Collected (inner V a) b (fun z => P z.1 z.2))

/-- 对实际构造层，高度保证 ω 在内。固定公理的封闭条件另列，
外延性、空集、正则性和无穷在传递层上由环境推出。 -/
def CheckedKP (V : Relation U) (a : U) : Prop :=
  SafeHull V a ∧ ∃ d t, RowTest V a d t ∧ Schemes V a d t

theorem compile_two [Nonempty U] (H : Core V) (r : RowTest V a d t)
    {b : Bool} {q : Formula} (h : Matrix b q) (ρ : ℕ → Inside V a) :
    ∃ f v, Args V d f v ∧ (b = true → SmallCode V f) ∧ ∀ x y : Inside V a,
      ReadTwo V d t f v x.val y.val ↔
      EdgeCode.Sat (inner V a) q (update (update ρ 0 x) 1 y) := by
  obtain ⟨v,n,m,g,l,σ,e⟩ := H.place r (fun i => some (ρ i)) (width q + 1)
  let idx := fun i => if i < width q then i else 0
  have entries (i) := e (idx i) (by unfold idx; split <;> omega) _ rfl
  have fit : Truth.Match V a v (σ ∘ idx) (ρ ∘ idx) := fun i => (entries i).2
  obtain ⟨k,s,o⟩ := kp_finite_succ H l
  obtain ⟨j,p,w⟩ := kp_finite_succ H o
  let code := update (update (σ ∘ idx) 0 n) 1 k
  have slots (i) : Mem V (code i) j := by
    apply (p _).mpr
    by_cases u : i = 1
    · subst i; exact .inr (update_self _ _ _)
    apply Or.inl
    unfold code
    rw [update_of_ne u]
    apply (s _).mpr
    by_cases u : i = 0
    · subst i; exact .inr (update_self _ _ _)
    rw [update_of_ne u]
    exact .inl (entries i).1
  have compiled : ∃ f, (b = true → SmallCode V f) ∧ Interprets V a d t j q code f := by
    cases b with
    | true =>
      obtain ⟨f,c,z⟩ := compile_small H r h j w code slots
      exact ⟨f,fun _ => c,z⟩
    | false =>
      obtain ⟨f,z⟩ := kp_represent H r h j w code slots
      exact ⟨f,by simp,z⟩
  obtain ⟨f,small,well,ev⟩ := compiled
  refine ⟨f,v,⟨m,n,k,j,g,s,p,well⟩,small,fun x y => ?_⟩
  have eval (u) (u0 : Mem V u d) (u1 : Val.Append V v x.val u)
      (z) (z0 : Mem V z d) (z1 : Val.Append V u y.val z) :
      Graph.Entry V t f z ↔ EdgeCode.Sat (inner V a) q (update (update ρ 0 x) 1 y) := by
    have gu := kp_push_length H r u0 g s u1
    have fit' := (fit.kp_next H 0 x g u1).kp_next H 1 y gu z1
    refine (ev z z0 (kp_push_length H r z0 gu p z1) _ fit').trans ?_
    apply (Ren.identity q).transfer _ (fun _ _ => rfl)
    intro i h
    by_cases h1 : i = 1
    · subst i; simp
    by_cases h0 : i = 0
    · subst i; simp
    simp [h1,h0,idx,BoundedDef.free_lt h]
  constructor
  · rintro ⟨u,u0,u1,z,z0,z1,m⟩
    exact (eval u u0 u1 z z0 z1).mp m
  intro h
  obtain ⟨u,u0,u1⟩ := r.1.2.2 _ m _ x.property
  obtain ⟨z,z0,z1⟩ := r.1.2.2 _ u0 _ y.property
  exact ⟨u,u0,u1,z,z0,z1,(eval u u0 u1 z z0 z1).mpr h⟩

theorem checked_kp [Nonempty U] (H : Core V) (wa : Mem V H.omega a)
    (test : CheckedKP V a) : KP (inner V a) := by
  letI : Nonempty (Inside V a) := ⟨⟨H.omega,wa⟩⟩
  obtain ⟨⟨tr,sum,pair⟩,d,t,r,schemes⟩ := test
  have unary {b : Bool} {q : Formula} (h : Matrix b q) (ρ : ℕ → Inside V a) :
      ∃ f v, Args V d f v ∧ (b = true → SmallCode V f) ∧
        (fun x : Inside V a => ReadTwo V d t f v x.val (ρ 1).val) =
        (fun x => EdgeCode.Sat (inner V a) q (update ρ 0 x)) := by
    obtain ⟨f,v,k,l,e⟩ := compile_two H r h ρ
    refine ⟨f,v,k,l,funext fun x => propext ?_⟩
    have same : update (update ρ 0 x) 1 (ρ 1) = update ρ 0 x := by
      funext i
      by_cases h : i=1
      · subst i; simp
      exact update_of_ne h _ _
    exact (e x (ρ 1)).trans (by rw [same])
  apply Schema.base_iff.mp
  intro p ok ρ ζ _
  cases ok with
  | collect m b =>
    apply (Schema.collect_real m b).mpr
    obtain ⟨f,v,k,l,e⟩ := compile_two H r m ρ
    have h := ((schemes f v k).2 (l rfl) (ρ 2)).2
    exact fun g => by
      obtain ⟨c,u⟩ := h (fun x mx => (exists_congr (e x)).mpr (g x mx))
      exact ⟨c,fun x mx => (exists_congr fun y => and_congr Iff.rfl (e x y)).mp (u x mx)⟩
  | induction m b =>
    apply (Schema.foundation_real m b).mpr
    obtain ⟨f,v,k,_,e⟩ := unary m ρ
    exact e ▸ (schemes f v k).1 (ρ 1)
  | basic b =>
    cases b with
    | sep m b =>
      apply (real_select b).mpr
      obtain ⟨f,v,k,l,e⟩ := unary m ρ
      have u := ((schemes f v k).2 (l rfl) (ρ 1)).1 (ρ 1)
      rw [e] at u
      obtain ⟨z,p⟩ := u
      exact ⟨z,fun x => (p x).trans (and_congr Iff.rfl (pure_same rfl m _ _ _ _ _))⟩
    | ext =>
      simp (disch:=decide) only [extensional,real_imp,real_all,real_iffF,Real,bel,
        update_self,update_of_ne]
      intro e
      apply Subtype.ext
      apply H.kp.facts.ext
      intro x
      exact ⟨fun h => (e ⟨x,tr _ (ρ 0).property _ h⟩).mp h,
        fun h => (e ⟨x,tr _ (ρ 1).property _ h⟩).mpr h⟩
    | empty =>
      simp (disch:=decide) only [emptyAx,Real,real_all,update_self,update_of_ne]
      obtain ⟨x,k,v⟩ := H.least.1.1
      exact ⟨⟨x,tr _ wa _ k⟩,fun y => v y.val⟩
    | pair =>
      simp (disch:=decide) only [pairAx,Real,real_all,real_iffF,real_alt,bel,update_self,update_of_ne]
      obtain ⟨x,k,h⟩ := pair _ (ρ 0).property _ (ρ 1).property
      exact ⟨⟨x,k⟩,fun y => (h y.val).trans (or_congr Subtype.val_inj Subtype.val_inj)⟩
    | union =>
      simp (disch:=decide) only [unionAx,Real,real_all,real_iffF,bounded,bel,update_self,update_of_ne]
      obtain ⟨x,k,h⟩ := sum _ (ρ 0).property
      refine ⟨⟨x,k⟩,fun y => ?_⟩
      constructor
      · intro l
        obtain ⟨t,m,n⟩ := h.2 _ l
        exact ⟨⟨t,tr _ (ρ 0).property _ m⟩,m,n⟩
      rintro ⟨t,m,n⟩
      exact h.1 _ m _ n
    | infinity =>
      refine ⟨⟨H.omega,wa⟩,(Head.inductive_real 0 (by decide) (by decide)).mpr ?_⟩
      rw [update_self]
      exact (Inside.inductive_iff tr _).mpr H.least.1
    | reg =>
      simp (disch:=decide) only [regAx,real_imp,real_all,Real,update_self,update_of_ne]
      rintro ⟨x,h⟩
      obtain ⟨y,m,l⟩ := H.kp.facts.regular (ρ 0).val ⟨x.val,h⟩
      exact ⟨⟨y,tr _ (ρ 0).property _ m⟩,m,fun t => l t.val⟩

end
end R5AdmissibleModel
