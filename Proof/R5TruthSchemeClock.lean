import R5TruthSchemeSwap

/-! 时钟由集合图展示。实数配对的两个部分投影按原有 ground.pair 构造。 -/
set_option autoImplicit false
namespace R5TruthScheme
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth Formula
open R5AdmissibleModel R5AdmissibleSemantics R5UpperTruth GapStudy.RealClock
open Val.Bounded (every every_real)
noncomputable section
variable {U : Type} {V : Relation U}

def cut : Formula := every 8 0 (iffF (bel 8 7) (.and (bel 8 5)
  (bounded 9 1 (.and (Graph.entry 4 9 6) (Graph.entry 2 8 9)))))

theorem cut_real {σ : ℕ → U} {D : (U → Prop) → Prop} {η : ℕ → U → Prop} :
    cut.Real V D σ η ↔ ∀z, Mem V z (σ 0) → (Mem V z (σ 7) ↔ Mem V z (σ 5) ∧
      ∃j, Mem V j (σ 1) ∧ Graph.Entry V (σ 4) j (σ 6) ∧ Graph.Entry V (σ 2) z j) := by
  simp (disch:=decide) only [cut,every_real,bounded,real_iffF,Real,Graph.entry_real,
    bel,Mem,update_self,update_of_ne]

theorem cut_matrix : Matrix false cut := every_matrix (by decide)
  (Val.iff_matrix (.mem _ _) (.both (.mem _ _) (.bd _ _ (by decide)
    (.both (Pure.entry_matrix _ _ _) (Pure.entry_matrix _ _ _)))))

variable [Nonempty U] {L : Layer V} (A : Frame L)
local instance existsM : Nonempty L.M := ⟨L.numObj⟩

abbrev T := inner (inL V) A.c
def emb (x : L.M) : A.C := ⟨x.val,A.inside x⟩
def fam : A.C := ⟨A.fam,(A.ad _).mpr (.inr rfl)⟩

theorem see (r i j : L.M) : Graph.Entry (T A) (emb A r) (emb A i) (emb A j) ↔
    Graph.Entry (L.named A.Z) r i j :=
  (A.passage.entry _ _ _).trans ((window L A.Z).entry r i j).symm

structure Display where
  I : A.B.model.F
  E : A.B.model.F
  O : L.M
  P : L.M
  Q : L.M
  order : A.B.Displays E O
  left : ∀z j : A.B.model.R, Graph.Entry (T A) (emb A P) (emb A z.val) (emb A j.val) ↔
    ∃x, A.B.ground.pair j x=z
  right : ∀z x : A.B.model.R, Graph.Entry (T A) (emb A Q) (emb A z.val) (emb A x.val) ↔
    ∃j, A.B.ground.pair j x=z

theorem display (I E : A.B.model.F) : ∃D : Display A, D.I=I ∧ D.E=E := by
  obtain ⟨O,o⟩ := A.B.display E
  obtain ⟨P,p⟩ := A.B.kp.relation A.B.D A.B.D
    (R:=fun z j => ∃x, Mem (L.named A.Z) x A.B.D ∧ A.B.realPair j x z)
    (D1.bounded (by kp_form))
  obtain ⟨Q,q⟩ := A.B.kp.relation A.B.D A.B.D
    (R:=fun z x => ∃j, Mem (L.named A.Z) j A.B.D ∧ A.B.realPair j x z)
    (D1.bounded (by kp_form))
  refine ⟨⟨I,E,O,P,Q,o,?_,?_⟩,rfl,rfl⟩
  · intro z j
    rw [see,p]
    exact ⟨fun ⟨_,_,x,m,h⟩ => ⟨⟨x,m⟩,(A.B.realPair_iff j ⟨x,m⟩ z).mp h⟩,
      fun ⟨x,h⟩ => ⟨z.property,j.property,x.val,x.property,(A.B.realPair_iff j x z).mpr h⟩⟩
  intro z x
  rw [see,q]
  exact ⟨fun ⟨_,_,j,m,h⟩ => ⟨⟨j,m⟩,(A.B.realPair_iff ⟨j,m⟩ x z).mp h⟩,
    fun ⟨j,h⟩ => ⟨z.property,x.property,j.val,j.property,(A.B.realPair_iff j x z).mpr h⟩⟩

namespace Display
variable {A} (D : Display A)

def env : ℕ → A.C
  | 0 => emb A A.B.D
  | 1 => emb A D.I.val
  | 2 => emb A D.P
  | 3 => emb A D.Q
  | 4 => emb A D.O
  | _ => fam A

def idx : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | _ => 5

theorem read (i j : A.B.model.R) : Graph.Entry (T A) (emb A D.O) (emb A i.val) (emb A j.val) ↔
    A.B.ground.edge D.E i j := (see A _ _ _).trans (D.order i j)

theorem member (X : A.B.model.F) (z : A.C) (m : Mem (T A) z (emb A X.val)) :
    ∃i : A.B.model.R, emb A i.val=z ∧ A.B.model.upper i X := by
  let x : L.M := ⟨z.val,L.trans _ X.val.property _ m⟩
  exact ⟨⟨x,X.property _ m⟩,Subtype.ext rfl,m⟩

theorem clock (q : EdgeCode.Sat (T A) R5UpperTruth.order (D.env ∘ idx)) :
    Clock A.B.ground D.I D.E := by
  obtain ⟨o,b⟩ := order_real.mp q
  change Linear (T A) (emb A D.I.val) (emb A D.O) at o
  refine ⟨fun i m e => o.irrefl (emb A i.val) m ((D.read i i).mpr e),?_,?_,?_⟩
  · intro i j k mi mj mk h t
    exact (D.read i k).mp (o.trans _ (emb A j.val) _ mi mj mk ((D.read i j).mpr h) ((D.read j k).mpr t))
  · intro i j mi mj
    have u := o.total (emb A i.val) (emb A j.val) mi mj
    exact u.imp (D.read i j).mp (fun v => v.imp
      (fun w => Subtype.ext (Subtype.ext (congrArg (fun z : A.C => z.val) w))) (D.read j i).mp)
  rintro Z ⟨i,m,n⟩
  obtain ⟨x,p,r,t⟩ := b (emb A Z.val) ((A.fam_iff _).mpr ⟨Z,rfl⟩) ⟨emb A i.val,m,n⟩
  obtain ⟨j,rfl,mj⟩ := member D.I x p
  exact ⟨j,mj,r,fun k mk e z => t (emb A k.val) mk z ((D.read k j).mpr e)⟩

def row (F : A.B.model.F) (i : A.B.model.R) (G : A.B.model.F) :=
  update (update (update D.env 5 (emb A F.val)) 6 (emb A i.val)) 7 (emb A G.val)

theorem history (F : A.B.model.F) (i : A.B.model.R) (G : A.B.model.F)
    (h : Restricts A.B.ground D.I D.E F i G) : EdgeCode.Sat (T A) cut (D.row F i G) := by
  apply cut_real.mpr
  intro z mz
  obtain ⟨z,rfl,_⟩ := member (A:=A) (allR A.B) z mz
  refine (h z).trans (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨j,m,e,x,t⟩
    exact ⟨emb A j.val,m,(D.read j i).mpr e,(D.left z j).mpr ⟨x,t⟩⟩
  rintro ⟨j,m,e,t⟩
  obtain ⟨j,rfl,mj⟩ := member D.I j m
  exact ⟨j,mj,(D.read j i).mp e,(D.left z j).mp t⟩

theorem edge (F : A.B.model.F) (i : A.B.model.R) (G : A.B.model.F) (x : A.B.model.R) :
    EdgeCode.Sat (T A) (digit 6 8) (update (D.row F i G) 8 (emb A x.val)) ↔ A.B.ground.edge F i x := by
  refine (digit_real 6 8 (by decide) (by decide)).trans ?_
  change Digit (T A) (emb A D.P) (emb A D.Q) (emb A F.val) (emb A i.val) (emb A x.val) ↔ _
  constructor
  · rintro ⟨z,m,e,r⟩
    obtain ⟨z,rfl,h⟩ := member F z m
    obtain ⟨y,u⟩ := (D.left z i).mp e
    obtain ⟨j,t⟩ := (D.right z x).mp r
    obtain ⟨rfl,rfl⟩ := A.B.ground.pair_eq (u.trans t.symm)
    change A.B.model.upper (A.B.ground.pair _ _) F
    exact u.symm ▸ h
  intro h
  let z := A.B.ground.pair i x
  exact ⟨emb A z.val,h,(D.left z i).mpr ⟨x,rfl⟩,(D.right z x).mpr ⟨i,rfl⟩⟩

end Display
end
end R5TruthScheme
