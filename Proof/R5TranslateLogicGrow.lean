import R5TranslateLogicScale

/-! 外部固定的关系宏另作有限次闭包。这个界不限制原式的树高。 -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace R5TranslateLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5AdmissibleModel R5UpperKB R5TranslatePool
open R5TruthLogic (Aligned)
open R5UpperTruth (Build)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    (M : Mode (inL V)) {n m f g : Obj V}

def Grow (L : Layer V) (r f g : Obj V) :=
  ∃ n, Mem (inL V) n L.c ∧ ∃ m, Mem (inL V) m L.c ∧ M.Scale n m ∧
   ((∃ u, Mem (inL V) u L.c ∧ ∃ v, Mem (inL V) v L.c ∧
      ∃ i, Mem (inL V) i L.c ∧ ∃ j, Mem (inL V) j L.c ∧
      ∃ k, Mem (inL V) k L.c ∧ ∃ l, Mem (inL V) l L.c ∧
      Graph.Pair (inL V) u i k ∧ Graph.Pair (inL V) v j l ∧ M.Slots i j ∧ M.Slots k l ∧
      ((InNode L 0 f n u ∧ InNode L 0 g m v) ∨ (InNode L 1 f n u ∧ InNode L 1 g m v))) ∨
    (∃ p, Mem (inL V) p L.c ∧ ∃ q, Mem (inL V) q L.c ∧ InNode L 2 f n p ∧ InNode L 2 g m q ∧
      Graph.Entry (inL V) r p q) ∨
    (∃ u, Mem (inL V) u L.c ∧ ∃ v, Mem (inL V) v L.c ∧
      ∃ p, Mem (inL V) p L.c ∧ ∃ q, Mem (inL V) q L.c ∧
      ∃ x, Mem (inL V) x L.c ∧ ∃ y, Mem (inL V) y L.c ∧
      InNode L 3 f n u ∧ InNode L 3 g m v ∧ Graph.Pair (inL V) u p x ∧ Graph.Pair (inL V) v q y ∧
      Graph.Entry (inL V) r p q ∧ Graph.Entry (inL V) r x y) ∨
    (∃ p, Mem (inL V) p L.c ∧ ∃ q, Mem (inL V) q L.c ∧ InNode L 4 f n p ∧ InNode L 4 g m q ∧
      Graph.Entry (inL V) r p q))

def Closed (L : Layer V) (r : Obj V) := ∀ f g n m, Graph.Entry (inL V) r f g →
  Well (inL V) f n → Well (inL V) g m → ∀ P : Obj V → Obj V → Prop, (∀ x y, Graph.Entry (inL V) r x y → Mem (inL V) x L.c → Mem (inL V) y L.c → P x y) →
    Aligned (inL V) P M.Slots n m f g

omit [Nonempty U] in
theorem same_arity {V : Relation U} {n m f : U} (u : Well V f n) (v : Arity V f m) : n=m :=
  (u.1.choose_spec.injective v.choose_spec).1

omit [Nonempty U] in
theorem node_arity {V : Relation U} {n m f x : U} {t} (u : Well V f n) (v : Node V f m t x) :
    n=m := same_arity u ⟨_,v.choose_spec.choose_spec.1⟩

theorem grow {r : Obj V} (c : Closed M L r) : ∃ t, Closed M L t ∧
    (∀ f g, Graph.Entry (inL V) r f g → Mem (inL V) f L.c → Mem (inL V) g L.c →
      Graph.Entry (inL V) t f g) ∧
    ∀ f g, Mem (inL V) f L.c → Mem (inL V) g L.c → Grow M L r f g → Graph.Entry (inL V) t f g := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨t,e⟩ := L.H.class_kp.relation L.c L.c
    (R:=fun f g => Graph.Entry (inL V) r f g ∨ Grow M L r f g)
    (D1.bounded (by unfold Grow; kp_form))
  have add (f g) (h : Graph.Entry (inL V) r f g) (a : Mem (inL V) f L.c) (b : Mem (inL V) g L.c) :=
    (e _ _).mpr ⟨a,b,.inl h⟩
  refine ⟨t,?_,add,fun _ _ a b h => (e _ _).mpr ⟨a,b,.inr h⟩⟩
  intro f g n m p wf wg P inc
  have sub (x y) (k : Graph.Entry (inL V) r x y) (a : Mem (inL V) x L.c) (b : Mem (inL V) y L.c) :=
    inc x y (add _ _ k a b) a b
  rcases (e _ _).mp p with ⟨_,_,h|⟨i,_,j,_,l,h⟩⟩
  · exact c _ _ _ _ h wf wg P sub
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,a,b,u,v,nd⟩|⟨_,ma,_,mb,⟨_,a⟩,⟨_,b⟩,k⟩|
    ⟨_,_,_,_,_,mp,_,mq,_,mx,_,my,⟨_,a⟩,⟨_,b⟩,x,y,h,k⟩|⟨_,mp,_,mq,⟨_,a⟩,⟨_,b⟩,k⟩
  · rcases nd with ⟨⟨_,s⟩,⟨_,t⟩⟩|⟨⟨_,s⟩,⟨_,t⟩⟩ <;> rw [node_arity wf s,node_arity wg t]
    · exact .inl ⟨_,_,_,_,_,_,a,b,u,v,.inl ⟨s,t⟩⟩
    exact .inl ⟨_,_,_,_,_,_,a,b,u,v,.inr ⟨s,t⟩⟩
  · rw [node_arity wf a,node_arity wg b]
    exact .inr (.inl ⟨_,_,a,b,sub _ _ k ma mb⟩)
  · rw [node_arity wf a,node_arity wg b]
    exact .inr (.inr (.inl ⟨_,_,_,_,_,_,a,b,x,y,sub _ _ h mp mq,sub _ _ k mx my⟩))
  rw [node_arity wf a,node_arity wg b]
  exact .inr (.inr (.inr ⟨_,_,a,b,sub _ _ k mp mq,(l.extend L.H.innerCore).2⟩))

noncomputable def tall : Formula → ℕ
  | .neg p | .ex _ p => tall p + 1
  | .and p q => max (tall p) (tall q) + 1
  | _ => 1

theorem tall_pos (p : Formula) : 0 < tall p := by cases p <;> simp [tall]

def Built (L : Layer V) (k : ℕ) (r : Obj V) :=
  ∀ {p : Formula} {σ τ : ℕ → Obj V} {n m f g : Obj V}, tall p ≤ k → M.Scale n m →
    (∀ i, M.Slots (σ i) (τ i)) → InBuild L n σ p f → InBuild L m τ p g → Graph.Entry (inL V) r f g


theorem grow_step {k : ℕ} {r : Obj V} (ih : Built M L k r) {p : Formula} {σ τ : ℕ → Obj V}
    (d : tall p ≤ k+1) (l : M.Scale n m) (s : ∀ i, M.Slots (σ i) (τ i))
    (u : InBuild L n σ p f) (v : InBuild L m τ p g) : Grow M L r f g := by
  obtain ⟨a,b⟩ := u
  obtain ⟨c,e⟩ := v
  refine ⟨n,(pair_down L a (arity b).choose_spec).1,m,(pair_down L c (arity e).choose_spec).1,l,?_⟩
  cases b with
  | eq h w =>
    cases e with
    | eq y z =>
      have i := node_down L a h
      have j := node_down L c y
      exact .inl ⟨_,i,_,j,_,(pair_down L i w).1,_,(pair_down L j z).1,_,(pair_down L i w).2,
        _,(pair_down L j z).2,w,z,s _,s _,.inl ⟨⟨a,h⟩,⟨c,y⟩⟩⟩
  | mem h w =>
    cases e with
    | mem y z =>
      have i := node_down L a h
      have j := node_down L c y
      exact .inl ⟨_,i,_,j,_,(pair_down L i w).1,_,(pair_down L j z).1,_,(pair_down L i w).2,
        _,(pair_down L j z).2,w,z,s _,s _,.inr ⟨⟨a,h⟩,⟨c,y⟩⟩⟩
  | neg h w =>
    cases e with
    | neg y z =>
      have i := node_down L a h
      have j := node_down L c y
      rw [tall,Nat.succ_le_succ_iff] at d
      exact .inr (.inl ⟨_,i,_,j,⟨a,h⟩,⟨c,y⟩,ih d l s ⟨i,w⟩ ⟨j,z⟩⟩)
  | both h w u v =>
    cases e with
    | both y z j t =>
      have i := node_down L a h
      have b := node_down L c y
      obtain ⟨mp,mx⟩ := pair_down L i w
      obtain ⟨mq,my⟩ := pair_down L b z
      rw [tall,Nat.succ_le_succ_iff,max_le_iff] at d
      exact .inr (.inr (.inl ⟨_,i,_,b,_,mp,_,mq,_,mx,_,my,⟨a,h⟩,⟨c,y⟩,w,z,
        ih d.1 l s ⟨mp,u⟩ ⟨mq,j⟩,ih d.2 l s ⟨mx,v⟩ ⟨my,t⟩⟩))
  | @ex _ _ i _ _ _ _ h t w =>
    cases e with
    | ex y j z =>
      have u := node_down L a h
      have v := node_down L c y
      rw [tall,Nat.succ_le_succ_iff] at d
      refine .inr (.inr (.inr ⟨_,u,_,v,⟨a,h⟩,⟨c,y⟩,
        ih d (l.more L.H.innerCore t j) ?_ ⟨u,w⟩ ⟨v,z⟩⟩))
      intro r
      by_cases q : r=i
      · subst r; simp only [Function.update_self]; exact (l.extend L.H.innerCore).1
      simp only [Function.update_of_ne q]; exact s _

theorem bounded_macros (L : Layer V) (k : ℕ) : ∃ r, Closed M L r ∧ Built M L k r := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  induction k with
  | zero =>
    obtain ⟨r,a⟩ := L.H.class_kp.relation L.c L.c (R:=fun x _ => x≠x) (D1.bounded (by kp_form))
    exact ⟨r,fun _ _ _ _ b => (((a _ _).mp b).2.2 rfl).elim,
      fun {p _ _ _ _ _ _} d => ((tall_pos p).not_ge d).elim⟩
  | succ k ih =>
    obtain ⟨r,c,b⟩ := ih
    obtain ⟨t,p,_,w⟩ := grow M c
    exact ⟨t,p,fun d l s u v => w _ _ u.1 v.1 (grow_step M b d l s u v)⟩

end
end R5TranslateLogic
