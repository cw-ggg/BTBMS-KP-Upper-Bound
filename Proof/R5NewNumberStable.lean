import R5NewNumberRead
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewNumber
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open R5NewClock.Proof R5NewClock.Proof.Pool R5TranslateVerified
open R5TranslateEnd (mark)
variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {L : Obj D → Obj D → Prop}
    {g : Obj D} {p q x y k : M.N}

/-! 任何内部矩阵都允许真表在被遮蔽的集合槽上换值。 -/
open Raw (PR PRPred Func)
section
variable {α : Type} [LinearOrder α] [Zero α] {U : ℕ → α → α → Prop} (r : RawModel U)

def Avoid (n y j e : α) := ∀ i, i < n → j ≠ dst r false e i ∧ (y ≠ i → j ≠ dst r true e i)

def Ready (n l y j e p : α) := p < n ∧ Fits r l e p ∧ Syntax r y p ∧ Ar r p ∧
    ¬Free r true y p ∧ Avoid r n y j e

theorem pr_avoid {a b c d : Func} (n : PR a) (y : PR b) (j : PR c) (e : PR d) :
    PRPred (fun r z => Avoid r (a r z) (b r z) (c r z) (d r z)) := by
  have u := (e.comp PR.id.left).pair PR.id.right
  have k (s) := ((j.comp PR.id.left).eq ((destP s).pr.comp u)).neg
  have h := ((y.comp PR.id.left).eq PR.id.right).neg
  refine (((k false).and (h.imp (k true))).allBound n).of_iff ?_
  intro N l z W r i
  simp only [Avoid,dst,r.left_pair,r.right_pair,ne_eq]

def Test (x : α) := Ready r (r.left (r.left (r.left x))) (r.right (r.left (r.left x)))
  (r.left (r.right (r.left x))) (r.right (r.right (r.left x))) (r.left (r.right x)) (r.right (r.right x))

theorem pr_test : PRPred Test := by
  have n := PR.id.left.left.left
  have l := PR.id.left.left.right
  have y := PR.id.left.right.left
  have j := PR.id.left.right.right
  have e := PR.id.right.left
  have p := PR.id.right.right
  exact (p.lt n).and ((pr_fits l e p).and ((pr_syntax y p).and ((pr_run arithT p).and
    ((pr_freeTest true y p).neg.and (pr_avoid n y j e)))))
end

variable (R B F g) (n l y j : M.N)

def Stable (p : M.N) := ∀ e, Ready R n l y j e p →
  Independent D (domain F) g (change B F) false j (out R e p)

variable {B F g} (A) (P : Pool W B F) (w : W.has g)
include P w A in
theorem stable_slice : Slice W (omegaObj D) (fun z => ∃ p, z = natObj D p ∧ Stable R B F g n l y j p) := by
  obtain ⟨c,_,t⟩ := pr_test
  let C := R.pair (R.pair n l) (R.pair y j)
  let Q := fun i => ∀ z, Here z → A.rel Raw.sndIndex z i →
    ∀ u, Here u → A.rel Raw.fstIndex u (natObj D C) → A.rel Raw.sndIndex u z →
    A.rel (Raw.runIndex c) u (natObj D R.one) →
    ∀ o, Here o → A.rel (Raw.runIndex bodyP.code) z o →
    ∀ v, mem v (domain F) → ∀ a, mem a (domain F) → updates (change B F) false j v a →
      (R5NewClock.bit g o v ↔ R5NewClock.bit g o a)
  have h : Obj.Plain W (OneArg D) Q := by
    refine Obj.Plain.forallPart false (Mark.const A.nums.omega) ?_
    intro Y υ π m z k
    refine (A.test _ k (m.pull (Mark.id W))).imp (Obj.Plain.forallPart false (Mark.const A.nums.omega) ?_)
    intro Z κ σ a u b
    have f (x) := Mark.const (τ:=κ) (Scope.down A.nums.omega (nat_mem D x))
    refine (A.test _ b (f C)).imp ((A.test _ b (a.pull k)).imp ((A.test _ b (f R.one)).imp
      (Obj.Plain.forallPart false (Mark.const A.nums.omega) ?_)))
    intro T η r d o q
    refine (A.test _ ((a.trans d).pull k) q).imp (Obj.Plain.forallPart false (Mark.const P.has) ?_)
    intro H θ s e v i
    refine Obj.Plain.forallPart false (Mark.const P.has) ?_
    intro I ξ z' b' a' p
    let g' := (e.trans b').pull q
    exact (P.change_plain false (Mark.const (Scope.down A.nums.omega (nat_mem D j))) (b'.pull i) p).imp
      ((R5NewClock.bit_plain (Mark.const w) g' (b'.pull i)).iff (R5NewClock.bit_plain (Mark.const w) g' p))
  refine (h.fast.sep A.nums.omega).congr ?_
  intro i mi
  obtain ⟨p,rfl⟩ := (numbers _).mp mi
  have e (u : M.N) : A.rel (Raw.runIndex c) (natObj D (R.pair C (R.pair u p))) (natObj D R.one) ↔
      Ready R n l y j u p := by
    rw [A.values,R.graph,t]
    simp only [Test,C,R.left_pair,R.right_pair]
  have v (u : M.N) : A.rel (Raw.runIndex bodyP.code) (natObj D (R.pair u p)) (natObj D (out R u p)) := by
    rw [A.values,R.graph]; exact (R.total _ bodyP.ns _).choose_spec
  constructor
  · intro a
    refine ⟨p,rfl,fun u b => a _ (nat_mem D (R.pair u p)) ?_ _ (nat_mem D (R.pair C (R.pair u p)))
      ?_ ?_ ((e u).mpr b) _ (nat_mem D _) (v u)⟩
    · rw [A.values,R.snd_graph,R.right_pair]
    · rw [A.values,R.fst_graph,R.left_pair]
    rw [A.values,R.snd_graph,R.right_pair]
  rintro ⟨p',r,b⟩ z mz a u mu f s h o mo v'
  obtain rfl := nat_inj D r
  obtain ⟨z,rfl⟩ := (numbers _).mp mz
  obtain ⟨u,rfl⟩ := (numbers _).mp mu
  obtain ⟨o,rfl⟩ := (numbers _).mp mo
  rw [A.values,R.snd_graph] at a
  rw [A.values,R.fst_graph] at f
  rw [A.values,R.snd_graph] at s
  have i : R.pair (R.left z) p = z := by rw [a,R.pair_unpair]
  have k : R.pair C z = u := by rw [f,s,R.pair_unpair]
  have m := v (R.left z)
  rw [A.values,R.graph,i] at m
  rw [A.values,R.graph] at v'
  rw [R.functional _ _ _ _ v' m]
  exact b (R.left z) ((e _).mp (by rw [i,k]; exact h))

variable {R A n l y j} (E : Table R A B F g V L)
include E in
theorem independent_rel (a : j ≠ x) (b : j ≠ y) :
    Independent D (domain F) g (change B F) false j (Rel R k x y) := by
  intro v m s t u
  rw [R5TranslateVerified.Rel,E.atomic 1 (by decide) _ _ m,E.atomic 1 (by decide) _ _ t,
    atom_rel R A,atom_rel R A]
  exact apply_same u (fun h => a h.2) (fun h => b h.2)

include P E in
theorem stable_step (forest : Forest R l n) (p : M.N)
    (ih : ∀ q, q < p → Stable R B F g n l y j q) : Stable R B F g n l y j p := by
  rintro e ⟨m,u,s,r,f,a⟩
  have node := forest _ m s.1 _ u.1 u.2
  have step {e' q} (c : Child R p q) (t : Fits R l e' q) (r' : Ar R q) (f' : ¬Free R true y q)
      (a' : Avoid R n y j e') := ih q c.1 e' ⟨c.1.trans m,t,s.child R c,r',f',a'⟩
  rcases s.root R with ⟨h,_⟩|⟨h,_⟩|⟨h,_,d⟩|⟨h,c,_,d⟩|⟨h,c,c',_,d⟩|⟨h,c,_,d⟩|⟨h,_⟩ <;>
    simp [Node,h,(numeral_inj R).eq_iff] at node
  · obtain ⟨_,_,i,k,_,o⟩ := node
    rw [o]
    intro v m' w t b
    rw [Eqn,E.atomic 0 (by decide) _ _ m',E.atomic 0 (by decide) _ _ t,atom_eq R A,atom_eq R A]
    exact apply_same b (fun h => (a _ i).1 h.2) (fun h => (a _ k).1 h.2)
  · obtain ⟨_,_,i,k,_,o⟩ := node
    rw [o]
    exact independent_rel E (a _ i).1 (a _ k).1
  · obtain ⟨_,_,i,k,_,o⟩ := node
    rw [o]
    exact independent_rel E (a _ i).1 ((a _ k).2 (fun b => f (d.mpr b)))
  · obtain ⟨ar,t,_,_,o⟩ := node
    intro v m' w t' b
    rw [o,E.negation _ _ m',E.negation _ _ t']
    exact not_congr (step c t (ar.mp r) (fun h => f (d.mpr h)) a _ m' _ t' b)
  · obtain ⟨ar,t,t',_,_,o⟩ := node
    intro v m' w m'' b
    rw [o,read_con E m',read_con E m'']
    exact and_congr (step c t (ar.mp r).1 (fun h => f (d.mpr (.inl h))) a _ m' _ m'' b)
      (step c' t' (ar.mp r).2 (fun h => f (d.mpr (.inr h))) a _ m' _ m'' b)
  · obtain ⟨ar,_,t⟩ := node
    rw [t.2.2.2.2,gen]
    intro v m' w m'' b
    rw [E.negation _ _ m',E.negation _ _ m'',E.negation _ _ m',E.negation _ _ m'']
    apply not_congr
    apply not_congr
    refine quantifier (c:=false) E P.slots ?_ _ m' _ m'' b
    intro k
    have ne := fun z => k ⟨rfl,z⟩
    have same := step c t.2.2.1 (ar.mp r) (fun h => f (d.mpr h)) (by
      intro i l
      obtain ⟨hit,stay,_,other⟩ := t.2.1 i l
      refine ⟨?_,by erw [other]; exact (a i l).2⟩
      by_cases eq : i = R.left (R.right p)
      · rw [(hit eq).2]; exact ne
      rw [(stay eq).2]; exact (a i l).1)
    intro v' mv' w' mw' b'
    rw [E.negation _ _ mv',E.negation _ _ mw',read_imp E mv',read_imp E mw',
      E.negation _ _ mv',E.negation _ _ mw']
    apply not_congr
    exact imp_congr (independent_rel E ne ne _ mv' _ mw' b') (not_congr (same _ mv' _ mw' b'))
  exact (node.1 r).elim

include P E w in
theorem stable (forest : Forest R l n) (p : M.N) : Stable R B F g n l y j p := by
  have sl := stable_slice R A n l y j P w
  have i := (well_mem A.nums.omega).induct A.nums.omega sl
  obtain ⟨z,r,k⟩ := i (by
    intro v m ih
    obtain ⟨a,rfl⟩ := (numbers _).mp m
    refine ⟨a,rfl,stable_step P E forest a ?_⟩
    intro b u
    obtain ⟨b',h,t⟩ := ih _ (nat_mem D b) ((nat_lt D _ _).mpr (by rw [R.less]; exact u))
    obtain rfl := nat_inj D h
    exact t) _ (nat_mem D p)
  obtain rfl := nat_inj D r
  exact k

end R5NewNumber
