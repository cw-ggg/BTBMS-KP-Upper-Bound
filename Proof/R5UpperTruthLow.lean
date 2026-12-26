import R5UpperTruthFrame

/-! 限量词的域槽只准取 ω 或 D。所有其他参数只要求逐项在 M 中。 -/
set_option autoImplicit false
namespace R5UpperTruth.Frame
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics GapStudy.RealClock
noncomputable section
variable {U : Type} [Nonempty U] {V : ℕ → U → U → Prop} {L : Layer V} (A : Frame L)
local instance existsM : Nonempty L.M := ⟨L.numObj⟩

/-- b 是 N 中的解析树证书。参数列 p 不包括族域这个对象。 -/
def Low (f p : Obj V) := Val.FunctionTo (inL V) L.c p ∧ ∃b, Tree (inL V) b ∧
  Mem (inL V) f b ∧ ∀u, Mem (inL V) u b → ∀n q, Node (inL V) u n 4 q →
    ∃m y g r z j S, Node (inL V) q m 3 y ∧ Graph.Pair (inL V) y g r ∧
      Node (inL V) g m 1 z ∧ Graph.Pair (inL V) z n j ∧ Graph.Entry (inL V) p j S ∧
      (S=L.H.natural ∨ S=A.B.D.val)

def eval (f p G i x : Obj V) :=
  R5AdmissibleSemantics.Query (inL V) (Val.Append (inL V)) f p A.c A.d A.t G i x

variable {f p : Obj V}

theorem prepare (l : A.Low f p) : ∃ F P a : L.M, F.val=f ∧ P.val=p ∧
    Val.FunctionTo (L.named A.Z) a P ∧ Sub (L.named A.Z) A.B.D a ∧
    Sub (L.named A.Z) A.B.H.omega a ∧ ∃ b, Guarded (inL V) b p a.val A.c ∧
      Tree (inL V) b ∧ Mem (inL V) f b := by
  obtain ⟨params,b,tr,root,guard⟩ := l
  let W := window L A.Z
  obtain ⟨n,q,_,ok⟩ := tr f root
  obtain ⟨F,_,rfl,_,_⟩ := W.read (show Well (inL V) f n from ⟨ok.arity,b,root,tr⟩)
  let P : L.M := ⟨p,L.finite_parameters params⟩
  obtain ⟨i,fin,len,_⟩ := params
  obtain ⟨j,rfl⟩ := W.nums fin
  obtain ⟨a,pa,da,na⟩ := carrier A.B ((W.finite j).mpr fin) ((W.onDomain P j).mpr len)
  refine ⟨F,P,a,rfl,rfl,pa,da,na,b,?_,tr,root⟩
  intro u h k r nd
  obtain ⟨m,y,g,z,o,t,S,c,d,e,l,v,s⟩ := guard u h k r nd
  refine ⟨m,y,g,z,o,t,S,c,d,e,l,v,?_,?_⟩
  · intro x hx
    rcases s with rfl|rfl
    · rw [A.numbers] at na
      exact na ⟨x,L.trans _ L.numObj.property _ hx⟩ hx
    exact da ⟨x,L.trans _ A.B.D.property _ hx⟩ hx
  intro x hx
  rcases s with rfl|rfl
  · exact A.trans _ (A.inside L.numObj) _ hx
  exact A.trans _ (A.inside A.B.D) _ hx

theorem recursion (l : A.Low f p) (I E : A.B.model.F) (clock : Clock A.B.ground I E) :
    ∃F : A.B.model.F,
      (∀z, A.B.model.upper z F → ∃j, A.B.model.upper j I ∧ ∃x, A.B.ground.pair j x=z) ∧
      ∀i, A.B.model.upper i I → ∃G, Restricts A.B.ground I E F i G ∧
        ∀x, A.B.ground.edge F i x ↔ A.eval f p G.val.val i.val.val x.val.val := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨F,P,a,rfl,rfl,pa,da,_,b,g,tr,root⟩ := A.prepare l
  exact outer_scheme (window L A.Z) L.H.innerCore (A:=a) (p:=P) (f:=F) A.B A.row
    A.inside g tr root pa da I E clock

theorem comprehend (l : A.Low f p) (G : L.M) (i : A.B.model.R) :
    (∃w : A.B.model.R, ∀x, A.B.model.lower x w ↔ A.eval f p G.val i.val.val x.val.val) ∧
    (∃w : A.B.model.F, ∀x, A.B.model.upper x w ↔ A.eval f p G.val i.val.val x.val.val) := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨F,P,a,rfl,rfl,pa,da,na,b,g,tr,root⟩ := A.prepare l
  exact outer_both (window L A.Z) L.H.innerCore (A:=a) (p:=P) (f:=F) A.B A.row
    A.inside g tr root pa da na G i.val (da i.val i.property)

theorem induction (G i : Obj V)
    (base : ∀x, Zero (inL V) x → A.eval f p G i x)
    (step : ∀x, Mem (inL V) x L.H.natural → A.eval f p G i x →
      ∀y, Check.Succ (inL V) x y → A.eval f p G i y) :
    ∀x, Mem (inL V) x L.H.natural → A.eval f p G i x := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  exact numeric_induction L.H.innerCore A.c A.d A.t f p G i base step

end
end R5UpperTruth.Frame
