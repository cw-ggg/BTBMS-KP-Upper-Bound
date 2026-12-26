import R5TranslatePoolGraph

/-! 只用通过原语法检查的码。归纳命题有界，归纳变量是模型内部的原码。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] {R : RawModel (E L)} {D : AtomRule (inL V)}

theorem valid_set (R : RawModel (E L)) : ∃b, ∀k : N L,
    Mem (inL V) k.val b ↔ ∃x, Syntax R x k := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨c,_,test⟩ := pr_syntax Raw.PR.id.left Raw.PR.id.right
  obtain ⟨g,a⟩ := R5AdmissibleModel.graph L.original (Raw.runIndex c)
  obtain ⟨r,d⟩ := R5AdmissibleModel.graph L.original Raw.sndIndex
  let w := L.H.natural
  obtain ⟨b,h⟩ := L.H.class_kp.separate w (P:=fun k => ∃z, Mem (inL V) z w ∧
    Graph.Entry (inL V) r z k ∧ Graph.Entry (inL V) g z R.one.val) (by kp_form)
  refine ⟨b,fun k => ?_⟩
  rw [h,and_iff_right (show Mem (inL V) k.val w from k.property)]
  constructor
  · rintro ⟨z,m,u,v⟩
    let i : N L := ⟨z,m⟩
    rw [(R.snd_graph i k).mp ((d i k).mp u)]
    exact ⟨_,(test R i).mp ((R.graph c i _).mp ((a i _).mp v))⟩
  rintro ⟨x,e⟩
  let i := R.pair x k
  refine ⟨_,i.property,(d i _).mpr ((R.snd_graph _ _).mpr (R.right_pair _ _).symm),
    (a i _).mpr ((R.graph _ _ _).mpr ((test R i).mpr ?_))⟩
  simpa only [i,R.left_pair,R.right_pair] using e

theorem induction {P : Obj V → Prop} (p : Def (inL V) {id} P)
    (step : ∀k x, Syntax R x k → (∀j, R5UpperTranslation.Child R k j → P j.val) → P k.val)
    {x k} (a : Syntax R x k) : P k.val := by
  obtain ⟨b,h⟩ := valid_set R
  have d : Def (inL V) {id} (fun i => Mem (inL V) i L.H.natural → Mem (inL V) i b → P i) :=
    (Def.mem ident (.const _)).imp ((Def.mem ident (.const _)).imp p)
  refine L.H.class_kp.induction (.small d) ?_ _ k.property ((h k).mpr ⟨x,a⟩)
  intro i ih m u
  let l : N L := ⟨i,m⟩
  obtain ⟨y,v⟩ := (h l).mp u
  exact step l y v fun j c => ih _ ((order L R j l).mp c.1) j.property ((h j).mpr ⟨y,v.child R c⟩)

def Supplies (D : AtomRule (inL V)) (base : Obj V) (L : Layer V) :=
  ∀n, FiniteOrd (inL V) n → Sub (inL V) base n → ∀a, Mem (inL V) a L.H.natural →
    ∀i j, Mem (inL V) i n → Mem (inL V) j n → ∃f, Well (inL V) f n ∧ D.read n a i j f

namespace Diagram
variable (Q : Diagram R D) {n A B f base : Obj V} {σ : Env L} {k : N L}

def Covered (base k : Obj V) := ∀n, Mem (inL V) n L.H.natural → Sub (inL V) base n →
  ∀A, Mem (inL V) A L.c → ∀B, Mem (inL V) B L.c →
    Total (inL V) L.H.natural n A → Total (inL V) L.H.natural n B →
      ∃f, Mem (inL V) f Q.d ∧ Q.P.Hit Q.g k n A B f

theorem use_covered (a : Q.Covered base k.val) (l : Sub (inL V) base n) (v : Maps L n A B σ) :
    ∃f, Q.At k n A B f := by
  obtain ⟨f,_,e⟩ := a _ (v.fin _ L.H.same_numbers.1) l _ v.fst.mem _ v.snd.mem
    (v.fst.total v.fin) (v.snd.total v.fin)
  exact ⟨f,e⟩

theorem variable_atom {τ ρ : N L → Obj V} (h : FiniteOrd (inL V) n)
    (a : Codes L n A τ) (b : Codes L n B ρ) (i j : N L) (t : ℕ) (p : t=0 ∨ t=1) :
    ∃f, Well (inL V) f n ∧ Q.P.VarAtom t n A B i.val j.val f := by
  have ma := L.trans _ L.numObj.property _ (small L h (a.slot i))
  have mb := L.trans _ L.numObj.property _ (small L h (b.slot j))
  obtain ⟨u,m,q⟩ := L.checked_in_L.1.closed.pair _ _ ma mb
  obtain ⟨f,d⟩ := Q.tag t h m
  refine ⟨f,kp_well_atom L.H.innerCore h ?_ q (a.slot i) (b.slot j),
    _,a.slot i,a.get h i,_,b.slot j,b.get h j,u,m,d,q⟩
  rcases p with rfl|rfl
  · exact .inl (Q.node d)
  exact .inr (Q.node d)

theorem bind_step (l : Sub (inL V) base n) (v : Maps L n A B σ) (s : Bool)
    (c : R5UpperTranslation.Child R k (R.right (R.right k)))
    (ih : Q.Covered base (R.right (R.right k)).val) :
    ∃f, Well (inL V) f n ∧ Q.P.Bind s Q.g k.val n A B (R.left (R.right k)).val
      (R.right (R.right k)).val f := by
  obtain ⟨m,e,fin⟩ := Truth.kp_finite_succ L.H.innerCore v.fin
  have mem : Mem (inL V) (if s then B else A) L.c := by
    split
    · exact v.snd.mem
    exact v.fst.mem
  obtain ⟨C,u,a⟩ := swap L mem (R.left (R.right k)) v.fin
  obtain ⟨p,j⟩ := Q.use_covered ih (fun y r => (e _).mpr (.inl (l y r))) (v.change e s _ u a)
  obtain ⟨f,b⟩ := Q.tag 4 v.fin (Q.pool.inside _ j.1)
  exact ⟨f,kp_well_ex L.H.innerCore v.fin (Q.node b) e (Q.well j),m,fin _ L.H.same_numbers.1,e,
    C,u,a,p,j.1,b,(R.right (R.right k)).property,(order L R _ _).mp c.1,j⟩

theorem build (s : Supplies D base L) (l : Sub (inL V) base n) (v : Maps L n A B σ)
    {x : N L} (w : Syntax R x k) (ih : ∀j, R5UpperTranslation.Child R k j → Q.Covered base j.val) :
    ∃f, Q.At k n A B f := by
  let H := L.H.innerCore
  have tag (i j) : (num R i).val = Q.P.num j ↔ i=j := (num_inj R).eq_iff
  let a := R.left (R.right k)
  let b := R.right (R.right k)
  rcases w.root R with ⟨t,_⟩|⟨t,_⟩|⟨t,_⟩|⟨t,c,_⟩|⟨t,c,d,_⟩|⟨t,c,_⟩|⟨t,c,_⟩
  · obtain ⟨f,h,p⟩ := Q.variable_atom v.fin v.fst v.fst a b 0 (.inl rfl)
    exact ⟨f,Q.enter v h (by simpa [Branch,Params.PoolBranch,t,tag] using p)⟩
  · obtain ⟨f,h,p⟩ := s n v.fin l _ a.property _ _ (v.fst.slot (R.left b)) (v.fst.slot (R.right b))
    have e : Q.P.RelAtom n A a.val b.val f :=
      ⟨_,(R.left b).property,(Q.left _ _).mpr rfl,_,(R.right b).property,(Q.right _ _).mpr rfl,
        _,v.fst.slot _,v.fst.get v.fin _,_,v.fst.slot _,v.fst.get v.fin _,p⟩
    exact ⟨f,Q.enter v h (by simpa [Branch,Params.PoolBranch,t,tag] using e)⟩
  · obtain ⟨f,h,p⟩ := Q.variable_atom v.fin v.fst v.snd a b 1 (.inr rfl)
    exact ⟨f,Q.enter v h (by simpa [Branch,Params.PoolBranch,t,tag] using p)⟩
  · obtain ⟨p,h⟩ := Q.use_covered (ih _ c) l v
    obtain ⟨f,q⟩ := Q.tag 2 v.fin (Q.pool.inside _ h.1)
    have e : Q.P.Neg Q.g k.val n A B (R.right k).val f :=
      ⟨p,h.1,q,(R.right k).property,(order L R _ _).mp c.1,h⟩
    exact ⟨f,Q.enter v (kp_well_not H v.fin (Q.node q) (Q.well h))
      (by simpa [Branch,Params.PoolBranch,t,tag] using e)⟩
  · obtain ⟨p,h⟩ := Q.use_covered (ih _ c) l v
    obtain ⟨q,j⟩ := Q.use_covered (ih _ d) l v
    obtain ⟨u,m,r⟩ := L.checked_in_L.1.closed.pair _ _ (Q.pool.inside _ h.1) (Q.pool.inside _ j.1)
    obtain ⟨f,y⟩ := Q.tag 3 v.fin m
    have e : Q.P.Both Q.g k.val n A B a.val b.val f :=
      ⟨u,m,y,p,h.1,q,j.1,r,⟨a.property,(order L R _ _).mp c.1,h⟩,b.property,(order L R _ _).mp d.1,j⟩
    exact ⟨f,Q.enter v (kp_well_and H v.fin (Q.node y) r (Q.well h) (Q.well j))
      (by simpa [Branch,Params.PoolBranch,t,tag] using e)⟩
  · obtain ⟨f,h,p⟩ := Q.bind_step l v false c (ih _ c)
    exact ⟨f,Q.enter v h (by simpa [Branch,Params.PoolBranch,t,tag] using p)⟩
  obtain ⟨f,h,p⟩ := Q.bind_step l v true c (ih _ c)
  exact ⟨f,Q.enter v h (by simpa [Branch,Params.PoolBranch,t,tag] using p)⟩

theorem total (s : Supplies D base L) (l : Sub (inL V) base n) (v : Maps L n A B σ)
    {x : N L} (w : Syntax R x k) : ∃f, Q.At k n A B f := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  have p : Def (inL V) {id} (Q.Covered base) := by unfold Covered; kp_form
  refine Q.use_covered (induction p ?_ w) l v
  intro i y u ih n m t A h B j a b
  obtain ⟨τ,c⟩ := recover L h a
  obtain ⟨ρ,e⟩ := recover L j b
  let σ' : Env L := fun z => if z then ρ else τ
  have f : FiniteOrd (inL V) n := fun z r => L.H.same_numbers.2 z r _ m
  have d : Maps L n A B σ' := ⟨f,c,e⟩
  obtain ⟨q,r⟩ := Q.build s t d u ih
  exact ⟨q,r.1,r⟩

end Diagram
end
end R5TranslatePool
