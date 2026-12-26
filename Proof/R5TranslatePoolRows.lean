import R5TranslatePoolUnique

/-! 对完整译本图作存在投影。键为模型原配对 (p,n)，值保留不同环境的全部副本。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] {R : RawModel (E L)} {D : AtomRule (inL V)}

namespace Diagram
variable (Q : Diagram R D)

def Reads (T : Obj V) := ∀p n : N L, ∀f,
  (Mem (inL V) f Q.d ∧ Graph.Entry (inL V) T (R.pair p n).val f) ↔ ∃σ, Q.I p n.val σ f

/-- 投影本身不使用关系原子的全定义或单值性。 -/
theorem project : ∃T, Q.Reads T := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨b,h⟩ := valid_set R
  let w := L.H.natural
  let F := fun z f => ∃p, Mem (inL V) p w ∧ Graph.Entry (inL V) Q.l z p ∧ Mem (inL V) p b ∧
    ∃n, Mem (inL V) n w ∧ Graph.Entry (inL V) Q.r z n ∧
    ∃A, Mem (inL V) A L.c ∧ ∃B, Mem (inL V) B L.c ∧ Bundle Q.P Q.g p n A B f
  obtain ⟨T,e⟩ := L.H.class_kp.relation w Q.d (R:=F) (D1.bounded (by unfold F; kp_form))
  refine ⟨T,?_⟩
  intro p n f
  rw [e]
  constructor
  · rintro ⟨_,_,_,k,m,a,u,j,l,c,A,s,B,t,v,y,q⟩
    have i : (⟨k,m⟩ : N L)=p := ((Q.left _ ⟨k,m⟩).mp a).trans (R.left_pair p n)
    have o : (⟨j,l⟩ : N L)=n := ((Q.right _ ⟨j,l⟩).mp c).trans (R.right_pair p n)
    obtain rfl : k=p.val := congrArg Subtype.val i
    obtain rfl : j=n.val := congrArg Subtype.val o
    obtain ⟨τ,d⟩ := recover L s v
    obtain ⟨ρ,g⟩ := recover L t y
    exact ⟨fun z => if z then ρ else τ,(h p).mp u,A,B,⟨fun x r => L.H.same_numbers.2 x r _ l,d,g⟩,q⟩
  rintro ⟨σ,u,A,B,v,q⟩
  exact ⟨q.1,(R.pair p n).property,q.1,p.val,p.property,(Q.left _ _).mpr (R.left_pair _ _).symm,
    (h p).mpr u,n.val,n.property,(Q.right _ _).mpr (R.right_pair _ _).symm,
    A,v.fst.mem,B,v.snd.mem,v.fst.total v.fin,v.snd.total v.fin,q⟩

theorem fixed {k x : N L} {base n A B : Obj V} {σ : Env L} (s : Supplies D base L) (r : Single D)
    (l : Sub (inL V) base n) (v : Maps L n A B σ) (u : Syntax R x k) : ∃!f, Q.I k n σ f := by
  obtain ⟨f,e⟩ := Q.total s l v u
  have i : Q.I k n σ f := ⟨⟨x,u⟩,A,B,v,e⟩
  exact ⟨f,i,fun _ j => Q.unique r u j i⟩

/-- 在更大元数下可用量词实际改出的槽图作为下一行的环境。 -/
theorem quantifier {k n : N L} {f : Obj V} {σ : Env L} {T : Obj V} (t : Q.Reads T)
    (i : Q.I k n.val σ f) (s : Bool) (a : R.left k = num R (if s then 6 else 5))
    (c : R5UpperTranslation.Child R k (R.right (R.right k))) :
    ∃g, ∃m : N L, Node (inL V) f n.val 4 g ∧ Check.Succ (inL V) n.val m.val ∧
      Q.I (R.right (R.right k)) m.val (push σ s (R.left (R.right k)) n.val) g ∧
      Mem (inL V) g Q.d ∧ Graph.Entry (inL V) T (R.pair (R.right (R.right k)) m).val g := by
  obtain ⟨g,m,u,b,j⟩ := Q.layout.bind s i a c
  let x : N L := ⟨m,Q.layout.finite j _ L.H.same_numbers.1⟩
  exact ⟨g,x,u,b,j,(t _ x _).mpr ⟨_,j⟩⟩

end Diagram

/-- 与 decode 同一批行、前缀、结论和数域。 -/
structure Input (R : RawModel (E L)) (h : N L) (u v w : Obj V) : Prop where
  slots : GraphOf L (slot R h) u
  prefixes : GraphOf L (cells R h) v
  statements : GraphOf L (stmt R h) w
  checked : Check R h
  last : Graph.Entry (inL V) w (top R h).val (lastProg.val R ((K L).right h)).val
  step : ∀i p : N L, Mem (inL V) i.val (R.S (top R h)).val → Graph.Entry (inL V) u i.val p.val →
    Row R h i p

namespace Input
variable {h : N L} {u v w : Obj V} (a : Input R h u v w)
include a

theorem prefix_step {i p b : N L} (m : Mem (inL V) i.val (top R h).val)
    (e : Graph.Entry (inL V) u i.val p.val) (l : Graph.Entry (inL V) v i.val b.val) :
    Graph.Entry (inL V) v (R.S i).val (R.S (R.pair p b)).val := by
  apply (a.prefixes _ _).mpr
  rw [(a.slots _ _).mp e,(a.prefixes _ _).mp l,a.checked.2.2.2.2.1 i ((order L R _ _).mpr m)]

theorem roots {i p k : N L} (m : Mem (inL V) i.val (R.S (top R h)).val)
    (e : Graph.Entry (inL V) u i.val p.val) (l : Graph.Entry (inL V) w i.val k.val) :
    Syntax R (R.left (R.right p)) k ∧
    Syntax R (R.left (R.right p)) (R.left (R.right (R.right (R.right p)))) ∧
    Syntax R (R.left (R.right p)) (R.right (R.right (R.right (R.right p)))) := by
  have b := a.step i p m e
  have j : k=R.left p := by rw [(a.slots _ _).mp e]; exact (a.statements _ _).mp l
  exact ⟨j.symm ▸ b.1,b.2.1,b.2.2.1⟩

theorem at_row (Q : Diagram R D) {T base A B : Obj V} {i k n : N L} {σ : Env L}
    (s : Supplies D base L) (r : Single D) (t : Q.Reads T) (l : Sub (inL V) base n.val)
    (z : Maps L n.val A B σ) (m : Mem (inL V) i.val (R.S (top R h)).val)
    (e : Graph.Entry (inL V) w i.val k.val) :
    ∃!f, Q.I k n.val σ f ∧ Well (inL V) f n.val ∧ Good (inL V) Q.d f ∧
      Mem (inL V) f Q.d ∧ Graph.Entry (inL V) T (R.pair k n).val f := by
  have b := (a.roots m ((a.slots i _).mpr rfl) e).1
  obtain ⟨f,j,y⟩ := Q.fixed s r l z b
  exact ⟨f,⟨j,Q.layout.well j,Q.layout.good b j,(t _ _ _).mpr ⟨_,j⟩⟩,fun _ v => y _ v.1⟩
end Input

/-- 真实通过头给出同一模型中的三图与整张语法图。 -/
theorem from_decode (L : Layer V) (D : AtomRule (inL V)) {h : N L}
    (ok : Accepted L R5UpperTranslation.D h) :
    ∃ (_ : LinearOrder (N L)) (_ : _root_.Zero (N L)) (R : RawModel (E L)),
    ∃ u v w, Input R h u v w ∧ ∃Q : Diagram R D, ∃T, Q.Reads T ∧ Layout R Q.d Q.I := by
  obtain ⟨l,z,R,u,v,w,a,b,c,e,t,p⟩ := decode L ok
  obtain ⟨Q⟩ := graph R D
  obtain ⟨T,j⟩ := Q.project
  exact ⟨l,z,R,u,v,w,⟨a,b,c,e,t,p⟩,Q,T,j,Q.layout⟩
end
end R5TranslatePool
