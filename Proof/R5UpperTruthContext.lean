import R5UpperTruthFormula
import R5UpperTruthLow

/-! 证明常量前缀。ρ 指向外层载体，σ 指向赋值的数值槽。 -/
set_option autoImplicit false
namespace R5UpperTruth.Frame
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth Formula
open R5AdmissibleModel R5AdmissibleSemantics
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} (A : Frame L)
local instance inhabitedM : Nonempty L.M := ⟨L.numObj⟩

abbrev C := Inside (inL V) A.c

def passage : Passage (inner (inL V) A.c) (inL V) := L.H.innerCore.passage A.trans (A.inside L.numObj)

structure Context (E : L.M) where
  l : L.M
  r : L.M
  R : L.M
  proj : A.projects l r
  display : A.B.Displays A.W R
  v : Obj V
  n : Obj V
  σ : ℕ → Obj V
  ρ : ℕ → A.C
  mv : Mem (inL V) v A.d
  len : Graph.OnDomain (inL V) v n
  fin : FiniteOrd (inL V) n
  slots : ∀i, Mem (inL V) (σ i) n
  fit : Truth.Match (inL V) A.c v σ ρ
  numbers : (ρ 0).val = L.H.natural
  reals : (ρ 1).val = A.B.D.val
  first : (ρ 2).val = l.val
  second : (ρ 3).val = r.val
  edge : (ρ 4).val = E.val
  rel : (ρ 5).val = R.val
  families : (ρ 6).val = A.fam
  fixed : (ρ 7).val = A.W.val.val

theorem context (E : L.M) : Nonempty (A.Context E) := by
  obtain ⟨l,r,p⟩ := A.projections
  obtain ⟨R,_,_,dis,_⟩ := A.ranked
  let val : ℕ → A.C
    | 0 => ⟨_,A.inside L.numObj⟩
    | 1 => ⟨_,A.inside A.B.D⟩
    | 2 => ⟨_,A.inside l⟩
    | 3 => ⟨_,A.inside r⟩
    | 4 => ⟨_,A.inside E⟩
    | 5 => ⟨_,A.inside R⟩
    | 6 => ⟨_,(A.ad _).mpr (.inr rfl)⟩
    | _ => ⟨_,A.inside A.W.val⟩
  obtain ⟨v,n,m,g,k,s,h⟩ := L.H.innerCore.place A.row (fun i => some (val i)) 8
  let ix := fun i => if i<8 then i else 0
  have u (i) := h (ix i) (by unfold ix; split <;> omega) _ rfl
  exact ⟨⟨l,r,R,p,dis,v,n,s ∘ ix,val ∘ ix,m,g,k,fun i => (u i).1,fun i => (u i).2,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

namespace Context
variable {A} {E : L.M} (K : A.Context E)

def index : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | _ => 6

theorem order_true : EdgeCode.Sat (inner (inL V) A.c) order (K.ρ ∘ index) := by
  let D := K.ρ 1
  let R := K.ρ 5
  let F := K.ρ 6
  let T := inner (inL V) A.c
  let emb : L.M → A.C := fun x => ⟨x.val,A.inside x⟩
  have real (x : A.C) (m : Mem T x D) : ∃i : A.B.model.R, emb i.val=x := by
    change Mem (inL V) x.val (K.ρ 1).val at m
    rw [K.reals] at m
    obtain ⟨i,h⟩ := (A.real_iff _).mp m
    exact ⟨i,Subtype.ext h⟩
  have read (i j : A.B.model.R) : Graph.Entry T R (emb i.val) (emb j.val) ↔ A.B.ground.edge A.W i j := by
    refine (A.passage.entry R (emb i.val) (emb j.val)).trans ?_
    change Graph.Entry (inL V) (K.ρ 5).val i.val.val j.val.val ↔ _
    rw [K.rel]
    exact ((window L A.Z).entry K.R i.val j.val).symm.trans (K.display i j)
  apply order_real.mpr
  change Linear T D R ∧ ∀b, Mem T b F → (∃x, Mem T x D ∧ Mem T x b) →
    ∃x, Mem T x D ∧ Mem T x b ∧ ∀y, Mem T y D → Mem T y b → ¬ Graph.Entry T R y x
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x m e
    obtain ⟨i,rfl⟩ := real x m
    exact A.full.1 i i.property ((read i i).mp e)
  · intro x y z mx my mz e h
    obtain ⟨i,rfl⟩ := real x mx
    obtain ⟨j,rfl⟩ := real y my
    obtain ⟨k,rfl⟩ := real z mz
    exact (read i k).mpr (A.full.2.1 i j k i.property j.property k.property
      ((read i j).mp e) ((read j k).mp h))
  · intro x y mx my
    obtain ⟨i,rfl⟩ := real x mx
    obtain ⟨j,rfl⟩ := real y my
    exact (A.full.2.2.1 i j i.property j.property).imp (read i j).mpr
      (fun q => q.imp (congrArg fun u : A.B.model.R => emb u.val) (read j i).mpr)
  rintro b mb ⟨x,m,h⟩
  change Mem (inL V) b.val (K.ρ 6).val at mb
  rw [K.families] at mb
  obtain ⟨Z,hZ⟩ := (A.fam_iff _).mp mb
  obtain rfl : emb Z.val=b := Subtype.ext hZ
  obtain ⟨i,rfl⟩ := real x m
  obtain ⟨j,_,k,u⟩ := A.full.2.2.2 Z ⟨i,i.property,h⟩
  refine ⟨emb j.val,?_,k,?_⟩
  · change Mem (inL V) j.val.val (K.ρ 1).val
    rw [K.reals]; exact j.property
  intro y my e f
  obtain ⟨z,rfl⟩ := real y my
  exact u z z.property ((read z j).mp f) e

end Context
end
end R5UpperTruth.Frame
