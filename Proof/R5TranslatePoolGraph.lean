import R5TranslatePoolRule

/-! 接到原 RawModel 的两个数值投影；在原隶属域上求解一次，不换模型。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] (R : RawModel (E L)) (D : AtomRule (inL V))

def params (d l r : Obj V) : Params (inL V) :=
  ⟨L.H.innerCore,L.c,d,l,r,fun i => (num R i).val,D⟩

structure Diagram where
  d : Obj V
  pool : Pool L d
  l : Obj V
  r : Obj V
  left : GraphOf L R.left l
  right : GraphOf L R.right r
  g : Obj V
  solved : (params R D d l r).Solved g

theorem graph : Nonempty (Diagram R D) := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨d,p⟩ := pool L
  obtain ⟨l,a⟩ := R5AdmissibleModel.graph L.original Raw.fstIndex
  obtain ⟨r,b⟩ := R5AdmissibleModel.graph L.original Raw.sndIndex
  obtain ⟨g,e⟩ := (params R D d l r).solve
  exact ⟨⟨d,p,l,r,fun i x => (a i x).trans (R.fst_graph i x),
    fun i x => (b i x).trans (R.snd_graph i x),g,e⟩⟩

theorem num_inj : Function.Injective (fun i => (num R i).val) := by
  have s : StrictMono (num R) := strictMono_nat_of_lt_succ fun i => by
    change num R i < R.S (num R i)
    rw [R.s]; exact R.M.lt_next _
  exact fun _ _ h => s.injective (Subtype.ext h)

namespace Diagram
variable {R D} (Q : Diagram R D) {n A B f : Obj V} {σ : Env L} {k : N L}

abbrev P := params R D Q.d Q.l Q.r
abbrev At (k : N L) (n A B f : Obj V) := Q.P.Hit Q.g k.val n A B f

def I : Image L := fun k n σ f => (∃x, Syntax R x k) ∧ ∃A B, Maps L n A B σ ∧ Q.At k n A B f

theorem child (h : Q.At k n A B f) : Parse.Child (inL V) Q.d n f :=
  ⟨h.1,_,h.2.1.choose_spec.2⟩

theorem well (h : Q.At k n A B f) : Well (inL V) f n := (Q.child h).well Q.pool.tree

theorem node {t : ℕ} {u : Obj V} (h : Q.P.HeadTag t f n u) : Node (inL V) f n t u :=
  ⟨_,_,h.choose_spec.2.1,h.choose_spec.2.2,(Q.P.H.numeral_exists t).choose_spec⟩

theorem tag (t : ℕ) (fin : FiniteOrd (inL V) n) {u : Obj V} (mu : Mem (inL V) u L.c) :
    ∃f, Q.P.HeadTag t f n u := by
  let H := L.H.innerCore
  have a := L.checked_in_L.1.closed
  have e := (H.numeral_exists t).choose_spec
  have mc := L.trans _ L.numObj.property _ (H.tag _ e)
  obtain ⟨b,v,q⟩ := a.pair _ _ mc mu
  obtain ⟨f,_,p⟩ := a.pair _ _ (L.trans _ L.numObj.property _ (fin _ H.least.1)) v
  exact ⟨f,b,v,p,q⟩

def Branch (k : N L) (n A B f : Obj V) := Q.P.PoolBranch Q.g k.val n A B (R.left k).val
  (R.right k).val (R.left (R.right k)).val (R.right (R.right k)).val f

theorem branch (h : Q.At k n A B f) : Q.Branch k n A B f := by
  obtain ⟨_,_,x,m,⟨p,_,q,_,c,d,e⟩,y⟩ := h
  obtain ⟨n',_,A',_,B',_,f',_,⟨p',_,q',_,c',d',e'⟩,s⟩ := (Q.solved _ k.property _ m).mp y
  obtain ⟨rfl,rfl⟩ := e.injective e'
  obtain ⟨rfl,rfl⟩ := c.injective c'
  obtain ⟨rfl,rfl⟩ := d.injective d'
  obtain ⟨t,mt,ht,u,mu,hu,a,ma,ha,b,mb,hb,z⟩ := s
  obtain rfl : t = (R.left k).val := congrArg Subtype.val ((Q.left k ⟨t,mt⟩).mp ht)
  obtain rfl : u = (R.right k).val := congrArg Subtype.val ((Q.right k ⟨u,mu⟩).mp hu)
  obtain rfl : a = (R.left (R.right k)).val := congrArg Subtype.val ((Q.left _ ⟨a,ma⟩).mp ha)
  obtain rfl : b = (R.right (R.right k)).val := congrArg Subtype.val ((Q.right _ ⟨b,mb⟩).mp hb)
  exact z

theorem enter (v : Maps L n A B σ) (h : Well (inL V) f n) (b : Q.Branch k n A B f) :
    Q.At k n A B f := by
  have s := L.checked_in_L.1.closed
  have m := (Q.pool.child h).1
  have u := v.fin _ L.H.same_numbers.1
  obtain ⟨p,mp,a⟩ := s.pair _ _ (L.trans _ L.numObj.property _ u) (Q.pool.inside _ m)
  obtain ⟨q,mq,c⟩ := s.pair _ _ v.fst.mem v.snd.mem
  obtain ⟨x,mx,e⟩ := s.pair _ _ mp mq
  have pk : Q.P.Pack n A B f x := ⟨p,mp,q,mq,a,c,e⟩
  refine ⟨m,Q.pool.arg h,x,mx,pk,(Q.solved _ k.property _ mx).mpr
    ⟨n,u,A,v.fst.mem,B,v.snd.mem,f,m,pk,?_⟩⟩
  exact ⟨_,(R.left k).property,(Q.left k _).mpr rfl,_,(R.right k).property,(Q.right k _).mpr rfl,
    _,(R.left (R.right k)).property,(Q.left _ _).mpr rfl,_,(R.right (R.right k)).property,
    (Q.right _ _).mpr rfl,b⟩

theorem atom {τ ρ : N L → Obj V} {t : ℕ} {i j : N L}
    (h : FiniteOrd (inL V) n) (a : Codes L n A τ) (b : Codes L n B ρ)
    (e : Q.P.VarAtom t n A B i.val j.val f) :
    ∃u, Node (inL V) f n t u ∧ Graph.Pair (inL V) u (τ i) (ρ j) := by
  obtain ⟨x,m,p,y,l,q,u,_,h₀,z⟩ := e
  obtain rfl := (a.entry i x (small L h m)).mp p
  obtain rfl := (b.entry j y (small L h l)).mp q
  exact ⟨_,Q.node h₀,z⟩

theorem rel (v : Maps L n A B σ) (h : Q.At k n A B f) (t : R.left k = num R 1) :
    D.read n (R.left (R.right k)).val (σ false (R.left (R.right (R.right k))))
      (σ false (R.right (R.right (R.right k)))) f := by
  obtain ⟨a,ma,ha,b,mb,hb,i,mi,hi,j,mj,hj,e⟩ := (Q.branch h).2.1 (congrArg Subtype.val t)
  let z := R.right (R.right k)
  obtain rfl : a=(R.left z).val := congrArg Subtype.val ((Q.left z ⟨a,ma⟩).mp ha)
  obtain rfl : b=(R.right z).val := congrArg Subtype.val ((Q.right z ⟨b,mb⟩).mp hb)
  obtain rfl := (v.fst.entry (R.left z) i (small L v.fin mi)).mp hi
  obtain rfl := (v.fst.entry (R.right z) j (small L v.fin mj)).mp hj
  exact e

theorem layout : Layout R Q.d Q.I where
  cover f m := .inl (Q.pool.tree f m)
  child := by rintro _ _ _ _ ⟨_,_,_,_,a⟩; exact Q.child a
  finite := by rintro _ _ _ _ ⟨_,_,_,v,_⟩; exact v.fin
  slots := by rintro _ _ _ _ ⟨_,_,_,v,_⟩; exact v.slot
  atom := by
    rintro k n σ f s ⟨_,A,B,v,h⟩ t
    have b := Q.branch h
    cases s
    · exact Q.atom v.fin v.fst v.fst (b.1 (congrArg Subtype.val t))
    exact Q.atom v.fin v.fst v.snd (b.2.2.1 (congrArg Subtype.val t))
  rel := by rintro _ _ _ _ ⟨_,_,_,_,e⟩ _; exact Q.pool.tree _ e.1
  neg := by
    rintro k n σ f ⟨⟨x,w⟩,A,B,v,h⟩ t c
    obtain ⟨p,_,u,_,_,e⟩ := (Q.branch h).2.2.2.1 (congrArg Subtype.val t)
    exact ⟨p,Q.node u,⟨x,w.child R c⟩,A,B,v,e⟩
  and := by
    rintro k n σ f ⟨⟨x,w⟩,A,B,v,h⟩ t c d
    obtain ⟨z,_,u,p,_,q,_,r,⟨_,_,e⟩,_,_,j⟩ := (Q.branch h).2.2.2.2.1 (congrArg Subtype.val t)
    exact ⟨z,p,q,Q.node u,r,⟨⟨x,w.child R c⟩,A,B,v,e⟩,⟨x,w.child R d⟩,A,B,v,j⟩
  bind := by
    rintro k n σ f s ⟨⟨x,w⟩,A,B,v,h⟩ t c
    have z := (Q.branch h).2.2.2.2.2
    have b : Q.P.Bind s Q.g k.val n A B (R.left (R.right k)).val
        (R.right (R.right k)).val f := by
      cases s
      · exact z.1 (congrArg Subtype.val t)
      exact z.2 (congrArg Subtype.val t)
    obtain ⟨m,_,l,C,u,p,q,_,r,_,_,e⟩ := b
    exact ⟨q,m,Q.node r,l,⟨x,w.child R c⟩,_,_,v.change l s _ u p,e⟩

end Diagram
end
end R5TranslatePool
