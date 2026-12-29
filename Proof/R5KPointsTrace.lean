import R5KPointsRows
import R5KPointsCollect
namespace R5KPoints
open GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : X → U}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z : U}
open R5KVector
variable [Nonempty U] {D : Stage V a k}

def TrueAt (D : Stage V a k) (g n f b t i j : U) :=
  ∃ q, Mem V q D.keys ∧ Atom D g n f b t i j q

def Mark (V : Relation U) (c t i j z : U) :=
  ∃ u, Mem V u c ∧ Graph.Pair V u t i ∧ Graph.Pair V z u j

def Trace (D : Stage V a k) (c g n f z : U) :=
  ∃t, Template V D.C.omega k n t ∧ ∃ i, Mem V i n ∧ ∃ j, Upto V n j ∧
    Mark V c t i j z ∧ TrueAt D g n f a t i j

def Positive (D : Stage V a k) (g p : U) :=
  ∀ n, Mem V n D.C.omega → ∀ f, Place V n a f →
  ∃ h, Place V n p h ∧ Freeze V n p f h ∧ ∀ t, Template V D.C.omega k n t →
    ∀ i, Mem V i n → ∀ j, Upto V n j → TrueAt D g n f a t i j → TrueAt D g n h a t i j

omit [Nonempty U] in
theorem Mark.inj {t' i' j' : U} (p : Mark V c t i j z) (q : Mark V c t' i' j' z) :
    t=t' ∧ i=i' ∧ j=j' := by
  obtain ⟨_,_,a,b⟩ := p
  obtain ⟨_,_,x,y⟩ := q
  obtain ⟨rfl,e⟩ := b.injective y
  exact ⟨(a.injective x).1,(a.injective x).2,e⟩

namespace Pool
variable (A : Pool D.C c d)
include A

omit [Nonempty U] in
theorem marks (td : Mem V t d) (id0 : Mem V i d) (jd : Mem V j d) :
    ∃z, Mem V z d ∧ Mark V c t i j z := by
  obtain ⟨u,ud,r⟩ := A.elem.pair _ td _ id0
  obtain ⟨z,zd,v⟩ := A.elem.pair _ ud _ jd
  exact ⟨_,zd,_,A.elem.sub _ ud,r,v⟩

theorem trace (B : Stock D) (safe : SafeHull V c) (num : Mem V n D.C.omega)
    (g f : U) : Coded V c d (Trace D c g n f) := by
  obtain ⟨m,mw,ms⟩ := D.C.least.1.2 _ num
  obtain ⟨b,b0⟩ := D.C.kp.separate B.forms (check_template (.const D.C.omega)
    (.const k) (.const n) ident)
  have bn (t) : Mem V t b ↔ Template V D.C.omega k n t :=
    (b0 t).trans (and_iff_right_of_imp (fun u => (B.form _).mpr u.1))
  have dom (t) (v : Mem V t b) : Vec V m k t := by
    have h := (bn _).mp v
    exact ⟨h.1.1,fun i j e => (ms j).mpr
      (h.2 _ (h.1.1.domain e) _ (h.1.2 _ _ e) e)⟩
  let P := fun t i j z => Mark V c t i j z ∧ TrueAt D g n f a t i j
  let Q := fun t i z => ∃ j, Mem V j m ∧ P t i j z
  let R := fun t z => ∃ i, Mem V i n ∧ Q t i z
  have at_i (t i) (td : Mem V t d) (id0 : Mem V i d) : Coded V c d (Q t i) := by
    refine A.collect_nat mw (R:=P t i) ?_ ?_
    · unfold P Mark TrueAt; kp_form; apply check_atom <;> kp_form
    intro j jm
    obtain ⟨z,zd,⟨u,uc,p,q⟩⟩ := A.marks td id0 (A.numbers _ (D.C.ord.1 _ mw _ jm))
    by_cases e : TrueAt D g n f a t i j
    · apply A.one zd
      intro y
      constructor
      · rintro ⟨⟨_,_,p',q'⟩,_⟩
        obtain rfl := D.C.same_pair p p'
        exact D.C.same_pair q' q
      rintro rfl
      exact ⟨⟨_,uc,p,q⟩,e⟩
    exact A.none (fun _ v => e v.2)
  have at_t (t) (tb : Mem V t b) : Coded V c d (R t) := by
    refine A.collect_nat num (R:=Q t) ?_ ?_
    · unfold Q P Mark TrueAt; kp_form; apply check_atom <;> kp_form
    intro i im
    have tm := (bn _).mp tb
    have td := A.tuple safe D.len tm.1.1 (fun _ _ e => A.numbers _ (tm.1.2 _ _ e))
    exact at_i t i td (A.numbers _ (D.C.ord.1 _ num _ im))
  have test : Def V (up {id} id) (fun z : U × U => R z.1 z.2) := by
    unfold R Q P Mark TrueAt; kp_form; apply check_atom <;> kp_form
  refine (A.collect_vec D.len mw dom test at_t).congr ?_
  intro z _
  constructor
  · rintro ⟨t,l,i,im,j,jm,v⟩
    exact ⟨_,(bn _).mp l,i,im,j,(ms _).mp jm,v⟩
  rintro ⟨t,l,i,im,j,jm,v⟩
  exact ⟨_,(bn _).mpr l,i,im,j,(ms _).mpr jm,v⟩

end Pool
end
end R5KPoints
