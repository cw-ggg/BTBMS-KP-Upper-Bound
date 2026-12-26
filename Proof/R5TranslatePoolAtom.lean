import R5TranslatePoolRows

/-! 原子展开只在固定的集合语言矩阵上作外部归纳；受检公式的深度仍为内部自然数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open OneY.PairPTO.ACA.Second Function R5AdmissibleModel R5UpperKB R5UpperTruth
namespace R5TranslatePool
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} (L : Layer V)

def InNode (t : ℕ) (f n u : Obj V) := Mem (inL V) f L.c ∧ Node (inL V) f n t u

theorem inNode_def {X : Type} {Γ : Set (X → Obj V)} (t : ℕ) {f n u : X → Obj V}
    (a : Term Γ f) (b : Term Γ n) (c : Term Γ u) :
    Def (inL V) Γ (fun z => InNode L t (f z) (n z) (u z)) := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  let H := L.H.innerCore
  obtain ⟨j,l⟩ := H.numeral_exists t
  have d : Def (inL V) Γ (fun z => Mem (inL V) (f z) L.c ∧ ∃x, Mem (inL V) x L.c ∧
      Graph.Pair (inL V) (f z) (n z) x ∧ Graph.Pair (inL V) x j (u z)) := by kp_form
  apply d.congr
  intro z
  constructor
  · rintro ⟨m,x,_,e,h⟩
    exact ⟨m,x,j,e,h,l⟩
  rintro ⟨m,x,y,⟨p,q,i,k,r⟩,h,e⟩
  obtain rfl := numeral_eq H l e
  exact ⟨m,x,L.trans _ (L.trans _ m _ ((r q).mpr (.inr rfl))) _ ((k x).mpr (.inr rfl)),
    ⟨p,q,i,k,r⟩,h⟩

theorem pair_down {z x y : Obj V} (m : Mem (inL V) z L.c) (e : Graph.Pair (inL V) z x y) :
    Mem (inL V) x L.c ∧ Mem (inL V) y L.c := by
  obtain ⟨_,q,_,k,r⟩ := e
  have a := L.trans _ m _ ((r q).mpr (.inr rfl))
  exact ⟨L.trans _ a _ ((k x).mpr (.inl rfl)),L.trans _ a _ ((k y).mpr (.inr rfl))⟩

theorem node_down {z n x : Obj V} {t : ℕ} (m : Mem (inL V) z L.c) (e : Node (inL V) z n t x) :
    Mem (inL V) x L.c := by
  obtain ⟨_,_,p,q,_⟩ := e
  exact (pair_down L (pair_down L m p).2 q).2

def InBuild (n : Obj V) (σ : ℕ → Obj V) (p : Formula) (f : Obj V) :=
  Mem (inL V) f L.c ∧ Build (inL V) n σ p f

omit [Nonempty U] in
theorem arity {n f : Obj V} {p : Formula} {σ : ℕ → Obj V} (h : Build (inL V) n σ p f) :
    Arity (inL V) f n := by
  have e {t u} (a : Node (inL V) f n t u) : Arity (inL V) f n := ⟨_,a.choose_spec.choose_spec.1⟩
  cases h <;> apply e <;> assumption

theorem inBuild_def (p : Formula) {X : Type} {Γ : Set (X → Obj V)} {n f : X → Obj V}
    {σ : X → ℕ → Obj V} (a : Term Γ n) (b : Term Γ f) (c : ∀i, Term Γ (fun x => σ x i)) :
    Def (inL V) Γ (fun z => InBuild L (n z) (σ z) p (f z)) := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  induction p generalizing X with
  | eq i j =>
    have e : Def (inL V) Γ (fun z => ∃u, Mem (inL V) u L.c ∧ InNode L 0 (f z) (n z) u ∧
        Graph.Pair (inL V) u (σ z i) (σ z j)) := by
      exact dSome (.const _) ((inNode_def L _ (b.fst _) (a.fst _) (.snd _ _)).and
        (PacketTower.pair (.snd _ _) ((c i).fst _) ((c j).fst _)))
    apply e.congr
    rintro z
    constructor
    · rintro ⟨_,_,⟨m,h⟩,q⟩; exact ⟨m,.eq h q⟩
    rintro ⟨m,h⟩
    cases h with | eq r q => exact ⟨_,node_down L m r,⟨m,r⟩,q⟩
  | rel t i j =>
    cases t with
    | zero =>
      have e : Def (inL V) Γ (fun z => ∃u, Mem (inL V) u L.c ∧ InNode L 1 (f z) (n z) u ∧
          Graph.Pair (inL V) u (σ z i) (σ z j)) := by
        exact dSome (.const _) ((inNode_def L _ (b.fst _) (a.fst _) (.snd _ _)).and
          (PacketTower.pair (.snd _ _) ((c i).fst _) ((c j).fst _)))
      apply e.congr
      rintro z
      constructor
      · rintro ⟨_,_,⟨m,h⟩,q⟩; exact ⟨m,.mem h q⟩
      rintro ⟨m,h⟩
      cases h with | mem r q => exact ⟨_,node_down L m r,⟨m,r⟩,q⟩
    | succ t =>
      apply (Def.eq a a).neg.congr
      intro z
      exact iff_of_false (fun e => e rfl) (by rintro ⟨_,h⟩; cases h)
  | mem i j | exSet i p =>
    apply (Def.eq a a).neg.congr
    intro z
    exact iff_of_false (fun e => e rfl) (by rintro ⟨_,h⟩; cases h)
  | neg p ih =>
    have e : Def (inL V) Γ (fun z => ∃u, Mem (inL V) u L.c ∧ InNode L 2 (f z) (n z) u ∧
        InBuild L (n z) (σ z) p u) := by
      apply dSome (.const _)
      exact (inNode_def L _ (b.fst _) (a.fst _) (.snd _ _)).and
        (ih (σ:=fun z => σ z.1) (a.fst _) (.snd _ _) (fun i => (c i).fst _))
    apply e.congr
    intro z
    constructor
    · rintro ⟨_,_,⟨m,h⟩,_,q⟩; exact ⟨m,.neg h q⟩
    rintro ⟨m,h⟩
    cases h with | neg r q => exact ⟨_,node_down L m r,⟨m,r⟩,node_down L m r,q⟩
  | and p q ih jh =>
    have e : Def (inL V) Γ (fun z => ∃u, Mem (inL V) u L.c ∧ InNode L 3 (f z) (n z) u ∧
        ∃x, Mem (inL V) x L.c ∧ ∃y, Mem (inL V) y L.c ∧ Graph.Pair (inL V) u x y ∧
        InBuild L (n z) (σ z) p x ∧ InBuild L (n z) (σ z) q y) := by
      apply dSome (.const _)
      apply Def.and (inNode_def L _ (b.fst _) (a.fst _) (.snd _ _))
      apply dSome (.const _)
      apply dSome (.const _)
      apply Def.and (by kp_form)
      apply Def.and
      · apply ih
        · kp_form
        · kp_form
        exact fun i => (((c i).fst id).fst id).fst id
      apply jh
      · kp_form
      · kp_form
      exact fun i => (((c i).fst id).fst id).fst id
    apply e.congr
    intro z
    constructor
    · rintro ⟨_,_,⟨m,h⟩,_,_,_,_,r,⟨_,i⟩,_,j⟩; exact ⟨m,.both h r i j⟩
    rintro ⟨m,h⟩
    cases h with
    | both t r i j =>
      have u := node_down L m t
      obtain ⟨x,y⟩ := pair_down L u r
      exact ⟨_,u,⟨m,t⟩,_,x,_,y,r,⟨x,i⟩,y,j⟩
  | ex i p ih =>
    have e : Def (inL V) Γ (fun z => ∃u, Mem (inL V) u L.c ∧ InNode L 4 (f z) (n z) u ∧
        ∃m, Mem (inL V) m L.c ∧ Check.Succ (inL V) (n z) m ∧
          InBuild L m (update (σ z) i (n z)) p u) := by
      apply dSome (.const _)
      apply Def.and (inNode_def L _ (b.fst _) (a.fst _) (.snd _ _))
      apply dSome (.const _)
      apply Def.and (by kp_form)
      apply ih
      · kp_form
      · kp_form
      intro j
      by_cases l : j=i
      · subst j; simp only [update_self]; exact (a.fst id).fst id
      simp only [update_of_ne l]; exact ((c j).fst id).fst id
    apply e.congr
    intro z
    constructor
    · rintro ⟨_,_,⟨m,h⟩,_,_,s,_,q⟩; exact ⟨m,.ex h s q⟩
    rintro ⟨m,h⟩
    cases h with
    | ex t s q =>
      have u := node_down L m t
      obtain ⟨_,j⟩ := arity q
      exact ⟨_,u,⟨m,t⟩,_,(pair_down L u j).1,s,u,q⟩

omit [Nonempty U] in
theorem build_single (H : Core V) {n f g : U} {σ : ℕ → U} {p : Formula}
    (e : Build V n σ p f) (k : Build V n σ p g) : f=g := by
  induction e generalizing g with
  | eq h q =>
    cases k with | eq r s => obtain rfl := H.same_pair q s; exact node_eq H h r
  | mem h q =>
    cases k with | mem r s => obtain rfl := H.same_pair q s; exact node_eq H h r
  | neg h _ ih =>
    cases k with | neg r s => obtain rfl := ih s; exact node_eq H h r
  | both h q _ _ ih jh =>
    cases k with
    | both r s y z =>
      obtain rfl := ih y
      obtain rfl := jh z
      obtain rfl := H.same_pair q s
      exact node_eq H h r
  | @ex n σ i p x f m h q _ ih =>
    cases k with
    | @ex _ _ _ _ _ _ l r s y =>
      obtain rfl : m=l := H.ext _ _ fun z => (q z).trans (s z).symm
      obtain rfl := ih y
      exact node_eq H h r

def names (r i j : Obj V) (x : ℕ) := if x=0 then r else if x=1 then i else j

/-- route(a,r) 让关系符 a 的一份读法使用关系图槽 r；允许程序号碰撞。 -/
def entries (route : Obj V) : AtomRule (inL V) where
  read n a i j f := ∃r, Mem (inL V) r n ∧ Graph.Entry (inL V) route a r ∧
    InBuild L n (names r i j) (Graph.entry 0 1 2) f
  test := by
    intro X Γ n a i j f h b c d e
    apply dSome h
    apply Def.and (Def.entry (.const _) (b.fst _) (.snd _ _))
    apply inBuild_def
    · exact h.fst _
    · exact e.fst _
    intro x
    unfold names
    split
    · exact Term.snd _ _
    split
    · exact c.fst _
    exact d.fst _

variable {L} {base route : Obj V}

def Routes (L : Layer V) (base route : Obj V) := ∀a, Mem (inL V) a L.H.natural →
  ∃r, Mem (inL V) r base ∧ Graph.Entry (inL V) route a r

omit [Nonempty U] in
theorem well_build (H : Core V) {n f : U} {σ : ℕ → U} {p : Formula}
    (e : Build V n σ p f) (h : FiniteOrd V n) (s : ∀i, Mem V (σ i) n) : Well V f n := by
  induction e with
  | eq r q => exact kp_well_atom H h (.inl r) q (s _) (s _)
  | mem r q => exact kp_well_atom H h (.inr r) q (s _) (s _)
  | neg r _ ih => exact kp_well_not H h r (ih h s)
  | both r q _ _ ih jh => exact kp_well_and H h r q (ih h s) (jh h s)
  | @ex n σ i p x f m r q _ ih =>
    obtain ⟨l,v,o⟩ := Truth.kp_finite_succ H h
    obtain rfl : m=l := H.ext _ _ fun z => (q z).trans (v z).symm
    exact kp_well_ex H h r q (ih o (next_slots q s i))

theorem routed {n r a i j : Obj V} (h : FiniteOrd (inL V) n)
    (e : Graph.Entry (inL V) route a r) (m : Mem (inL V) r n)
    (u : Mem (inL V) i n) (v : Mem (inL V) j n) :
    ∃f, Well (inL V) f n ∧ (entries L route).read n a i j f ∧
      Build (inL V) n (names r i j) (Graph.entry 0 1 2) f := by
  let H := L.H.innerCore
  obtain ⟨f,b⟩ := build H (Pure.entry_matrix 0 1 2) h (names r i j)
  have s : ∀x, Mem (inL V) (names r i j x) n := by
    intro x
    unfold names
    split_ifs <;> assumption
  have y := well_build H b h s
  obtain ⟨z,k⟩ := pool L
  exact ⟨f,y,⟨r,m,e,k.inside _ (k.child y).1,b⟩,b⟩

theorem Routes.supply (a : Routes L base route) : Supplies (entries L route) base L := by
  intro n h l x m i j u v
  obtain ⟨r,w,t⟩ := a x m
  obtain ⟨f,e,b,_⟩ := routed (L:=L) h t (l _ w) u v
  exact ⟨f,e,b⟩

theorem entry_single (L : Layer V) (a : ∀⦃x r s⦄, Graph.Entry (inL V) route x r →
    Graph.Entry (inL V) route x s → r=s) : Single (entries L route) := by
  rintro n x i j f g ⟨r,_,p,_,b⟩ ⟨s,_,q,_,c⟩
  obtain rfl := a p q
  exact build_single L.H.innerCore b c

end
end R5TranslatePool
