import R5TranslatePoolAtom

/-! 原通过行、双环境总图与可选的关系图槽。多值版本完全不要求原子单值。 -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] {R : RawModel (E L)} {D : AtomRule (inL V)}

namespace Diagram
variable (Q : Diagram R D)

/-- 剔除未通过语法检查的键和不合法的槽图，只保留真实记录。 -/
def ExactGraph (G : Obj V) := ∀k : N L, ∀x, Graph.Entry (inL V) G k.val x ↔
  Mem (inL V) x L.c ∧ (∃y, Syntax R y k) ∧
  ∃n A B f σ, Q.P.Pack n A B f x ∧ Maps L n A B σ ∧ Q.At k n A B f

theorem restrict : ∃G, Q.ExactGraph G := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨b,h⟩ := valid_set R
  let F := fun k x => Mem (inL V) k b ∧ ∃n, Mem (inL V) n L.H.natural ∧
    ∃A, Mem (inL V) A L.c ∧ ∃B, Mem (inL V) B L.c ∧
    ∃f, Mem (inL V) f Q.d ∧ Q.P.Pack n A B f x ∧ Bundle Q.P Q.g k n A B f
  obtain ⟨G,e⟩ := L.H.class_kp.relation L.H.natural L.c (R:=F) (D1.bounded (by unfold F; kp_form))
  refine ⟨G,fun k x => ?_⟩
  rw [e,and_iff_right (show Mem (inL V) k.val L.H.natural from k.property)]
  constructor
  · rintro ⟨m,u,n,l,A,s,B,t,f,_,p,v,y,q⟩
    obtain ⟨τ,d⟩ := recover L s v
    obtain ⟨ρ,g⟩ := recover L t y
    exact ⟨m,(h k).mp u,n,A,B,f,fun z => if z then ρ else τ,p,
      ⟨fun x r => L.H.same_numbers.2 x r _ l,d,g⟩,q⟩
  rintro ⟨m,u,n,A,B,f,σ,p,v,q⟩
  exact ⟨m,(h k).mpr u,n,v.fin _ L.H.same_numbers.1,A,v.fst.mem,B,v.snd.mem,f,q.1,
    p,v.fst.total v.fin,v.snd.total v.fin,q⟩

theorem exact_iff {G : Obj V} (a : Q.ExactGraph G) {k : N L} {n f : Obj V} {σ : Env L} :
    Q.I k n σ f ↔ ∃A B x, Maps L n A B σ ∧ Q.P.Pack n A B f x ∧ Graph.Entry (inL V) G k.val x := by
  constructor
  · rintro ⟨u,A,B,v,q⟩
    obtain ⟨x,m,p,_⟩ := q.2.2
    exact ⟨A,B,x,v,p,(a _ _).mpr ⟨m,u,n,A,B,f,σ,p,v,q⟩⟩
  rintro ⟨A,B,x,v,⟨p,_,q,_,c,d,e⟩,j⟩
  obtain ⟨_,u,n',A',B',f',_,⟨p',_,q',_,c',d',e'⟩,_,b⟩ := (a _ _).mp j
  obtain ⟨rfl,rfl⟩ := e.injective e'
  obtain ⟨rfl,rfl⟩ := c.injective c'
  obtain ⟨rfl,rfl⟩ := d.injective d'
  exact ⟨u,A,B,v,b⟩

def Copy (T : Obj V) (k n : N L) (σ : Env L) := ∃f,
  Q.I k n.val σ f ∧ Well (inL V) f n.val ∧ Good (inL V) Q.d f ∧
  Mem (inL V) f Q.d ∧ Graph.Entry (inL V) T (R.pair k n).val f

theorem copy {T base A B : Obj V} {k x n : N L} {σ : Env L} (s : Supplies D base L)
    (t : Q.Reads T) (l : Sub (inL V) base n.val) (z : Maps L n.val A B σ)
    (u : Syntax R x k) : Q.Copy T k n σ := by
  obtain ⟨f,e⟩ := Q.total s l z u
  have i : Q.I k n.val σ f := ⟨⟨x,u⟩,A,B,z,e⟩
  exact ⟨f,i,Q.well e,Q.layout.good u i,(t _ _ _).mpr ⟨_,i⟩⟩

/-- 同一程序号可以按任一已登记的图槽生成原子副本。 -/
theorem use_entry {route n A B r : Obj V} (M : Diagram R (entries L route)) {x k : N L}
    {σ : Env L} (u : Syntax R x k) (v : Maps L n A B σ) (t : R.left k = num R 1)
    (e : Graph.Entry (inL V) route (R.left (R.right k)).val r) (m : Mem (inL V) r n) :
    ∃f, M.I k n σ f ∧ R5UpperTruth.Build (inL V) n
      (names r (σ false (R.left (R.right (R.right k)))) (σ false (R.right (R.right (R.right k)))))
      (Graph.entry 0 1 2) f := by
  let b := R.right (R.right k)
  obtain ⟨f,h,p,c⟩ := routed (L:=L) v.fin e m (v.fst.slot (R.left b)) (v.fst.slot (R.right b))
  have a : M.P.RelAtom n A (R.left (R.right k)).val b.val f :=
    ⟨_,(R.left b).property,(M.left _ _).mpr rfl,_,(R.right b).property,(M.right _ _).mpr rfl,
      _,v.fst.slot _,v.fst.get v.fin _,_,v.fst.slot _,v.fst.get v.fin _,p⟩
  have tag (i j) : (num R i).val = M.P.num j ↔ i=j := (num_inj R).eq_iff
  exact ⟨f,⟨⟨x,u⟩,A,B,v,M.enter v h (by simpa [Branch,Params.PoolBranch,t,tag] using a)⟩,c⟩

end Diagram

theorem Input.copies {h : N L} {u v w : Obj V} (a : Input R h u v w)
    (Q : Diagram R D) {T base A B : Obj V} {i p k n : N L} {σ : Env L}
    (s : Supplies D base L) (t : Q.Reads T) (l : Sub (inL V) base n.val)
    (z : Maps L n.val A B σ) (m : Mem (inL V) i.val (R.S (top R h)).val)
    (e : Graph.Entry (inL V) u i.val p.val) (j : Graph.Entry (inL V) w i.val k.val) :
    Q.Copy T k n σ ∧ Q.Copy T (R.left (R.right (R.right (R.right p)))) n σ ∧
    Q.Copy T (R.right (R.right (R.right (R.right p)))) n σ := by
  obtain ⟨b,c,d⟩ := a.roots m e j
  exact ⟨Q.copy s t l z b,Q.copy s t l z c,Q.copy s t l z d⟩

/-- 句法候选上界。仅列举前缀内所有可被指名的槽，不判定具体程序的语义。 -/
theorem candidates (L : Layer V) {base r : Obj V} (m : Mem (inL V) r base) :
    ∃route, Routes L base route ∧ ∀a j, Graph.Entry (inL V) route a j ↔
      Mem (inL V) a L.H.natural ∧ Mem (inL V) j base := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨route,h⟩ := L.H.class_kp.relation L.H.natural base (R:=fun a _ => a=a)
    (D1.bounded (by kp_form))
  exact ⟨route,fun a u => ⟨r,m,(h a r).mpr ⟨u,m,rfl⟩⟩,
    fun a j => (h _ _).trans (and_congr Iff.rfl (and_iff_left rfl))⟩

/-- 每个实际行，包括末行，在给定前缀的所有合法槽图中有副本。 -/
theorem actual (L : Layer V) {h : N L} (ok : Accepted L R5UpperTranslation.D h)
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G) :
    ∃ (_ : LinearOrder (N L)) (_ : _root_.Zero (N L)) (R : RawModel (E L)),
    ∃ u v w, Input R h u v w ∧ ∃route, (∀a j, Graph.Entry (inL V) route a j ↔
      Mem (inL V) a L.H.natural ∧ Mem (inL V) j J.n) ∧
    ∃Q : Diagram R (entries L route), ∃Y T, Q.ExactGraph Y ∧ Q.Reads T ∧
      Layout R Q.d Q.I ∧ Tree (inL V) Q.d ∧
      (∀i k n : N L, Mem (inL V) i.val (R.S (top R h)).val → Graph.Entry (inL V) w i.val k.val →
        Sub (inL V) J.n n.val → ∀A B σ, Maps L n.val A B σ → Q.Copy T k n σ) ∧
      Q.Copy T (lastProg.val R ((K L).right h)) ⟨J.n,J.fin _ L.H.same_numbers.1⟩
        (fun _ _ => J.σ 0) := by
  obtain ⟨route,a,e⟩ := candidates L (J.slots 4)
  obtain ⟨l,z,R,u,v,w,b,Q,T,t,y⟩ := from_decode L (entries L route) ok
  obtain ⟨Y,d⟩ := Q.restrict
  have every (i k n : N L) (m : Mem (inL V) i.val (R.S (top R h)).val)
      (j : Graph.Entry (inL V) w i.val k.val) (s : Sub (inL V) J.n n.val) (A B σ)
      (r : Maps L n.val A B σ) : Q.Copy T k n σ :=
    (b.copies Q a.supply t s r m ((b.slots i _).mpr rfl) j).1
  refine ⟨l,z,R,u,v,w,b,route,e,Q,Y,T,d,t,y,Q.pool.tree,every,?_⟩
  obtain ⟨A,r⟩ := Maps.constant L J.fin (J.slots 0)
  exact every (top R h) _ _ ((order L R _ _).mp (by rw [R.s]; exact R.M.lt_next _))
    b.last (fun _ q => q) A A _ r

end
end R5TranslatePool
