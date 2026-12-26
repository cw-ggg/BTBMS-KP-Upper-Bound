import R5TranslateAtomsFuel
import R5TranslateAtomsNumber

/-! 在同一张图及其前缀投影上同时得到实际原子、换槽、扩张及数值叶接线。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateAtoms
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse Truth
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5AdmissibleSemantics
open R5TranslateImp
open R5TranslateSymbols (P fuel)
open R5TranslateRows (add plus_step plus_zero)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
open R5TranslatePool (entries Diagram Single Supplies)
open R5TranslateShifts (Templates)
open R5TranslateProgram (Data DiagramFor I Terminal)
open R5TranslateEnd (mark)
open R5TranslateSymbols (ruleFor Result)
open R5TranslateRows (Axioms ValidAt Shifts Expand width)

variable {J R} {r : Obj V} {b h d e k i : N L}

theorem Routing.extend {W : F.Context G} (p : Routing J R b r) (s : Sub (inL V) J.v W.v) :
    Routing W R b r := by
  have m : Sub (inL V) J.n W.n := by
    intro x z
    obtain ⟨y,t,_⟩ := J.len.2 _ z
    exact W.len.domain (s.move t)
  refine ⟨fun _ _ l => m _ (p.inside _ _ l),p.one,?_,?_⟩
  · intro a u
    obtain ⟨x,z,t⟩ := p.total a u
    exact ⟨x,m _ z,t⟩
  intro a l
  obtain ⟨x,t,g,w,y⟩ := p.program a l
  exact ⟨x,t,g,s.move w,y⟩

/-- 直接用于任一原行下方的带标记程序原子。 -/
theorem Routing.at_row (p : Routing J R b r) (u : Within R h b)
    (C : R5TranslateSymbols.Compatible R J d e) (g : Graphs J (tests fuel d e))
    (l : i<R.S (top R h)) {x y : N L} (a : R5TranslateVerified.Rel R (mark R k) x y ≤ stmt R h i) :
    Reads J (ruleFor J R (entries L r) d e) (mark R k) (Run k) :=
  R5TranslateAtoms.program C g (fun _ => p.read (u.row l a))

variable (R J)

theorem allocate (h extra : N L) : ∃W : F.Context G, Sub (inL V) J.v W.v ∧ W.σ=J.σ ∧
    W.l=J.l ∧ W.r=J.r ∧ W.R=J.R ∧ ∃b r, extra<b ∧ num R basics<b ∧ Within R h b ∧ Routing W R b r := by
  obtain ⟨a,m,u⟩ := bound R h (max extra (num R basics))
  obtain ⟨W,s,t,_,l,r,g,_,y⟩ := bank J R a
  have v := (le_max_left _ _).trans_lt m
  obtain ⟨q,p⟩ := route y (lt_of_le_of_lt (by rw [R.z]; exact R.M.zero _) v)
  exact ⟨W,s,t,l,r,g,a,q,v,(le_max_right _ _).trans_lt m,u,p⟩

theorem base (ok : Accepted L P h) (eg : Edges P h G) (extra : N L) :
    ∃K : F.Context G, Sub (inL V) J.v K.v ∧ (∀i, i<8 → K.σ i=J.σ i) ∧
      ∃b r, extra<b ∧ Within R h b ∧ Routing K R b r ∧
      ∃flag d, ∃Q : DiagramFor K R (entries L r) h d, ∃T q f,
        Result R K h (entries L r) flag d Q T q f ∧
        ∀k, k<b → Reads K (ruleFor K R (entries L r) d (R.right (R.right h))) (mark R k) (Run k) := by
  obtain ⟨W,s,t,_,_,_,b,r,v,_,u,p⟩ := allocate J R h extra
  obtain ⟨K,m,w,flag,d,build⟩ := R5TranslateSymbols.prepareFor R W ok eg
  have a := p.extend m
  obtain ⟨Q,T,q,f,y⟩ := build _ a.rules.2.1 a.rules.2.2
  exact ⟨K,fun _ l => m _ (s _ l),fun i l => (w i l).trans (congrFun t i),b,r,v,u,a,
    flag,d,Q,T,q,f,y,fun _ l => program y.agreed y.graphs (fun _ => a.read l)⟩

abbrev checked := R5TranslateProgram.program

structure Placed (h b : N L) (r : Obj V) (flag : Bool) (d : N L)
    (Q : DiagramFor J R (entries L r) h d) (T S q f : Obj V) : Prop where
  within : Within R h b
  basic : num R basics < b
  routing : Routing J R b r
  template : Templates (entries L r) J.n
  single : Single (entries L r)
  all : Supplies (entries L r) J.n L
  data : Data J R checked h flag d
  terminal : Terminal J R (entries L r) h flag d Q T S q f
  shifts : Shifts R h (I J Q)
  expand : ∀C, Expand R h C (I J Q)
  read : ∀k, k<b → Reads J (ruleFor J R (entries L r) d (R.right (R.right h))) (mark R k) (Run k)
  axioms : Remaining J R h d Q → ∃e, Axioms R h (R5TranslateRows.cap R h (width J R)) (I J Q)
    (fun n f => J.Leaf n f ∨ e n f) ∧ ValidAt J e
  reject : Remaining J R h d Q → ¬∃ X, Mem (inL V) X F.B.D.val ∧ J.Describes X

theorem actual (F : R5UpperTruth.Frame L) (ok : Accepted L checked h) (extra : N L) :
    ∃ G : L.M, Edges P h G ∧ (∀ x y : N L, Graph.Entry (inL V) G.val x.val y.val ↔
      ∃ t, Machine.Cert R checked h x y t) ∧
    ∀ J : F.Context G, ∃ K : F.Context G, Sub (inL V) J.v K.v ∧
      K.l=J.l ∧ K.r=J.r ∧ K.R=J.R ∧ (∀ i, i<8 → K.σ i=J.σ i) ∧
    ∃ b r, extra<b ∧ ∃flag d, ∃Q : DiagramFor K R (entries L r) h d, ∃T S q f,
      Placed K R h b r flag d Q T S q f := by
  obtain ⟨G,eg,cert,prep⟩ := R5TranslateProgram.unified R F ok
  refine ⟨G,eg,cert,?_⟩
  intro J
  obtain ⟨W,s,t,l,r,g,b,z,v,c,u,p⟩ := allocate J R h extra
  obtain ⟨K,m,l',r',g',w,flag,d,data,build⟩ := prep W
  have a := p.extend m
  obtain ⟨te,one,sup⟩ := a.rules
  obtain ⟨Q,T,S,q,f,y,sh,ex,_,_⟩ := build _ one sup te
  have ax := fun (rem : Remaining K R h d Q) => a.axioms u c data rem
  exact ⟨K,fun _ j => m _ (s _ j),l'.trans l,r'.trans r,g'.trans g,fun i j => (w i j).trans
    (congrFun t i),b,z,v,flag,d,Q,T,S,q,f,u,c,a,te,one,sup,data,y,sh,ex,
    fun _ j => program y.original.agreed data.graphs (fun _ => a.read j),ax,
    fun rem => y.reject ⟨sh,ex _,ax rem⟩⟩


variable {J R} {flag : Bool} {Q : DiagramFor J R (entries L r) h d} {T S q f : Obj V}

theorem Placed.at_image (a : Placed J R h b r flag d Q T S q f) (l : i<R.S (top R h))
    {x y : N L} (j : R5TranslateVerified.Rel R (mark R k) x y ≤ stmt R h i)
    {n g v u w : Obj V} {σ : Env L}
    (m : I J Q (R5TranslateVerified.Rel R (mark R k) x y) n σ g)
    (mv : Mem (inL V) v F.d) (sub : Sub (inL V) J.v v) (len : Graph.OnDomain (inL V) v n)
    (h₁ : Graph.Entry (inL V) v (σ false x) u) (h₂ : Graph.Entry (inL V) v (σ false y) w) :
    Graph.Entry (inL V) F.t g v ↔ ∃s t : N L, s.val=u ∧ t.val=w ∧ ∃z, Machine.Yes R P k s t z := by
  refine (a.read k (a.within.row l j) (R5TranslateNumber.read_rel m.2) mv sub len h₁ h₂).trans ?_
  exact exists_congr fun s => exists_congr fun t => and_congr_right fun _ =>
    and_congr_right fun _ => exists_congr (yes R k s t)

end
end R5TranslateAtoms
