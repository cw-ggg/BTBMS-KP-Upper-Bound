import R5TranslatePoolTotal

/-! 编码图在 ω 外可不同。同槽函数给同一译本，异环境则保留全部副本。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation
namespace R5TranslatePool
variable {U : Type} {T : Relation U}

def AgreeOn (T : Relation U) (w A B : U) := ∀i, Mem T i w → ∀y, Mem T y w →
  (Graph.Entry T A i y ↔ Graph.Entry T B i y)

def Bundle (P : Params T) (g k n A B f : U) := Total T P.H.omega n A ∧ Total T P.H.omega n B ∧
  P.Hit g k n A B f

/-- 原子只需在相同符号、元数和两个实参槽下单值。 -/
def Single (D : AtomRule T) := ∀⦃n a i j f g⦄, D.read n a i j f → D.read n a i j g → f=g

theorem numeral_eq (H : Core T) {c e : U} {t : ℕ}
    (l : Check.NatAt T t c) (k : Check.NatAt T t e) : c=e := by
  induction t generalizing c e with
  | zero => exact H.ext _ _ (fun x => iff_of_false (l x) (k x))
  | succ t ih =>
    obtain ⟨u,p,a⟩ := l
    obtain ⟨v,q,b⟩ := k
    obtain rfl := ih p q
    exact H.ext _ _ (fun x => (a x).trans (b x).symm)

theorem node_eq (H : Core T) {n f g u : U} {t : ℕ}
    (p : Node T f n t u) (q : Node T g n t u) : f=g := by
  obtain ⟨b,c,a,h,l⟩ := p
  obtain ⟨d,e,i,j,k⟩ := q
  obtain rfl : c=e := numeral_eq H l k
  obtain rfl := H.same_pair h j
  exact H.same_pair a i
end R5TranslatePool

namespace GapStudy.Separation
open R5TranslatePool
variable {U X : Type} [Nonempty U] {T : Relation U} {Γ : Set (X → U)}

theorem check_AgreeOn {w A B : X → U} (a : Term Γ w) (b : Term Γ A) (c : Term Γ B) :
    Def T Γ (fun z => AgreeOn T (w z) (A z) (B z)) := by unfold AgreeOn; kp_form

theorem check_Bundle (P : Params T) {g k n A B f : X → U} (r : Term Γ g) (s : Term Γ k)
    (t : Term Γ n) (a : Term Γ A) (b : Term Γ B) (c : Term Γ f) :
    Def T Γ (fun z => Bundle P (g z) (k z) (n z) (A z) (B z) (f z)) := by unfold Bundle; kp_form
end GapStudy.Separation

namespace R5TranslatePool
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} {n A B : Obj V}
    {τ : N L → Obj V}

theorem Codes.agree (a : Codes L n A τ) (b : Codes L n B τ) : AgreeOn (inL V) L.H.natural A B :=
  fun i u y m => (a.entry ⟨i,u⟩ y m).trans (b.entry ⟨i,u⟩ y m).symm

theorem Codes.move (a : Codes L n A τ) (v : Mem (inL V) B L.c)
    (p : AgreeOn (inL V) L.H.natural A B) : Codes L n B τ :=
  ⟨v,a.slot,fun i y m => (p _ i.property y m).symm.trans (a.entry i y m)⟩

namespace Diagram
variable [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)} {D : AtomRule (inL V)}
    (Q : Diagram R D) {k : N L}

def Functional (k : Obj V) := ∀n, Mem (inL V) n L.H.natural →
  ∀A, Mem (inL V) A L.c → ∀B, Mem (inL V) B L.c → ∀f, Mem (inL V) f Q.d → Bundle Q.P Q.g k n A B f →
  ∀C, Mem (inL V) C L.c → ∀E, Mem (inL V) E L.c → ∀g, Mem (inL V) g Q.d → Bundle Q.P Q.g k n C E g →
  AgreeOn (inL V) L.H.natural A C → AgreeOn (inL V) L.H.natural B E → f=g

def Unique (k : N L) := ∀⦃n σ f g⦄, Q.I k n σ f → Q.I k n σ g → f=g

theorem unique_iff {x} (u : Syntax R x k) : Q.Functional k.val ↔ Q.Unique k := by
  constructor
  · rintro h n σ f g ⟨_,A,B,v,a⟩ ⟨_,C,E,w,b⟩
    exact h _ (v.fin _ L.H.same_numbers.1) A v.fst.mem B v.snd.mem f a.1
      ⟨v.fst.total v.fin,v.snd.total v.fin,a⟩ C w.fst.mem E w.snd.mem g b.1
      ⟨w.fst.total w.fin,w.snd.total w.fin,b⟩ (v.fst.agree w.fst) (v.snd.agree w.snd)
  rintro h n m A p B q f _ ⟨a,b,e⟩ C l E r g _ ⟨_,_,d⟩ t y
  obtain ⟨τ,c⟩ := recover L p a
  obtain ⟨ρ,j⟩ := recover L q b
  let σ : Env L := fun s => if s then ρ else τ
  have v : Maps L n A B σ := ⟨fun z k => L.H.same_numbers.2 z k _ m,c,j⟩
  have w : Maps L n C E σ := ⟨v.fin,c.move l t,j.move r y⟩
  exact h (n:=n) (σ:=σ) ⟨⟨x,u⟩,A,B,v,e⟩ ⟨⟨x,u⟩,C,E,w,d⟩

theorem unique_step (r : Single D) {x} (u : Syntax R x k)
    (ih : ∀j, R5UpperTranslation.Child R k j → Q.Unique j) : Q.Unique k := by
  intro n σ f g p q
  let H := L.H.innerCore
  have y := Q.layout
  have atom (s : Bool) (t : R.left k = num R (if s then 2 else 0)) : f=g := by
    obtain ⟨_,a,b⟩ := y.atom s p t
    obtain ⟨_,c,d⟩ := y.atom s q t
    obtain rfl := H.same_pair b d
    exact node_eq H a c
  have bind (s : Bool) (t : R.left k = num R (if s then 6 else 5))
      (e : R5UpperTranslation.Child R k (R.right (R.right k))) : f=g := by
    obtain ⟨_,m,a,b,j⟩ := y.bind s p t e
    obtain ⟨_,l,c,d,i⟩ := y.bind s q t e
    obtain rfl : m=l := H.ext _ _ (fun z => (b z).trans (d z).symm)
    obtain rfl := ih _ e j i
    exact node_eq H a c
  rcases u.root R with ⟨t,_⟩|⟨t,_⟩|⟨t,_⟩|⟨t,b,_⟩|⟨t,b,h,_⟩|⟨t,b,_⟩|⟨t,b,_⟩
  · exact atom false t
  · obtain ⟨_,_,_,a,b⟩ := p
    obtain ⟨_,_,_,c,d⟩ := q
    exact r (Q.rel a b t) (Q.rel c d t)
  · exact atom true t
  · obtain ⟨_,a,c⟩ := y.neg p t b
    obtain ⟨_,e,d⟩ := y.neg q t b
    obtain rfl := ih _ b c d
    exact node_eq H a e
  · obtain ⟨_,_,_,a,d,j,l⟩ := y.and p t b h
    obtain ⟨_,_,_,c,e,i,m⟩ := y.and q t b h
    obtain rfl := ih _ b j i
    obtain rfl := ih _ h l m
    obtain rfl := H.same_pair d e
    exact node_eq H a c
  · exact bind false t b
  exact bind true t b

theorem unique (r : Single D) {x} (u : Syntax R x k) : Q.Unique k := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  have p : Def (inL V) {id} Q.Functional := by unfold Functional; kp_form
  exact (Q.unique_iff u).mp (induction p (fun _ _ v ih => (Q.unique_iff v).mpr
    (Q.unique_step r v (fun _ c => (Q.unique_iff (v.child R c)).mp (ih _ c)))) u)

end Diagram
end
end R5TranslatePool
