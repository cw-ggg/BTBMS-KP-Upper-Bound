import R5TranslateLowWorld
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateLow
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
open R5UpperTruth (Frame MemAt EqualTruth Both memAt_iff)
open R5TranslatePool (Diagram AtomRule Maps)
open R5TranslateRows (Decoder succ)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : Frame L} {G : L.M} {J : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q x y d w n : N L} {f g v : Obj V} {σ : Env L}
variable {s : Bool} {b i e : N L}
open GapStudy.ThreeSort (Low Full)
open R5UpperChecker (put emit)
local notation "World" => GapStudy.ThreeSort.Env
variable {ρ : World F.B.model} {j : ℕ} {u z : Obj V}

def Interprets (J : F.Context G) (Q : Diagram R A) (p : N L) (P : World F.B.model → Prop) :=
  ∀ {e n σ v ρ f}, AtWorld J R e p n σ v ρ → Q.I (code R e p) n.val σ f →
    (Graph.Entry (inL V) F.t f v ↔ P ρ)

def Realizes (J : F.Context G) (_Q : Diagram R A) (k : ℕ) :=
  ∀ {m i l f v} {a b : F.B.model.N}, A.read m (R5TranslateEnd.mark R (num R k)).val i l f →
    Mem (inL V) v F.d → Sub (inL V) J.v v → Graph.OnDomain (inL V) v m →
    Graph.Entry (inL V) v i a.val.val → Graph.Entry (inL V) v l b.val.val →
    (Graph.Entry (inL V) F.t f v ↔ F.B.model.pred k a b)

namespace Interprets
variable {P H : World F.B.model → Prop} (D : Decoder R Q.d Y Q.I) (T : Tags J Q)

include D in
theorem negative (h : Interprets J Q p P) : Interprets J Q (neg R p) (fun ρ => ¬P ρ) := by
  intro e n σ v ρ f a i
  obtain ⟨_,b,u⟩ := (a.reading i).negative D
  exact u.trans (not_congr (h a.negative b.image))

include D in
theorem conjunction (h : Interprets J Q p P) (l : Interprets J Q q H) :
    Interprets J Q (Con R p q) (fun ρ => P ρ ∧ H ρ) := by
  intro e n σ v ρ f a i
  obtain ⟨_,_,b,c,u⟩ := (a.reading i).conjunction D
  exact u.trans (and_congr (h a.conjunction.1 b.image) (l a.conjunction.2 c.image))

include D T in
theorem every {X : Type} (val : X → L.M) (put : World F.B.model → X → World F.B.model)
    (dom : ∀ x, Mem (inL V) x (domain F j) ↔ ∃ a, (val a).val=x)
    (shift : ∀ ρ x, ShiftAt F ρ (put ρ x) j (val x).val)
    (b : Binder R j p q) (h : Interprets J Q q P) :
    Interprets J Q p (fun ρ => ∀ x, P (put ρ x)) := by
  intro e n σ v ρ f a i
  obtain ⟨_,step,t⟩ := (a.reading i).quantifier D T a.sub b
  refine t.trans ⟨?_,?_⟩
  · intro u x
    have m := (dom _).mpr ⟨x,rfl⟩
    obtain ⟨z,mz,ap⟩ := F.row.1.2.2 _ a.row _ (F.inside (val x))
    exact (h (a.extend b (shift ρ x) m mz ap) (step _ m _ mz ap).image).mp
      (u _ (F.inside (val x)) m _ mz ap)
  intro u y _ m z mz ap
  obtain ⟨x,rfl⟩ := (dom _).mp m
  exact (h (a.extend b (shift ρ x) m mz ap) (step _ m _ mz ap).image).mpr (u x)

include D T in
theorem allN (h : Interprets J Q q P) :
    Interprets J Q (ex R 5 R.zero q) (fun ρ => ∀ x, P (ρ.bind .num x)) :=
  every D T (j:=0) (fun x : F.B.model.N => x.val) (fun ρ => ρ.bind .num) F.num_iff
    shift_num (.inl ⟨rfl,_,rfl⟩) h

include D T in
theorem allR (h : Interprets J Q q P) :
    Interprets J Q (allF R 1 q) (fun ρ => ∀ x, P (ρ.bind .real x)) :=
  every D T (j:=1) (fun x : F.B.model.R => x.val) (fun ρ => ρ.bind .real) F.real_iff
    shift_real (.inr (.inl ⟨rfl,rfl⟩)) h

theorem family_binder (R : RawModel (E L)) (q : N L) : Binder R 2 (allF R 2 q) q :=
  .inr (.inr ⟨rfl,_,R5TranslateEnd.S_ne R R.zero,rfl⟩)

include D T in
theorem allTop (h : Interprets J Q q P) :
    Interprets J Q (allF R 2 q) (fun ρ => ∀ x, P (ρ.top x)) :=
  every D T (j:=2) (fun x : F.B.model.F => x.val) (fun ρ => ρ.top) F.fam_iff
    shift_family (family_binder R _) h

variable (l m : ℕ)

theorem equal : Interprets J Q (Eqn R (num R l) (num R m)) (fun ρ => ρ.n l=ρ.n m) := by
  intro e n σ v ρ f a i
  obtain ⟨_,_,_,_,k⟩ := a.call.step
  have h := k.1 (R.left_pair _ _)
  simp only [Eqn,R.left_pair,R.right_pair] at h
  obtain ⟨x,y,r,_,s,_,u⟩ := (a.reading i).equal
  rw [a.len.single r (a.read 0 (by decide) l (inside h.1.2).1),
    a.len.single s (a.read 0 (by decide) m (inside h.1.2).2)] at u
  exact u.trans ⟨fun e => Subtype.ext (Subtype.ext e),fun e => congrArg (fun x : F.B.model.N => x.val.val) e⟩

include T in
theorem member : Interprets J Q (R.pair (num R 2) (R.pair (num R l) (num R m)))
    (fun ρ => F.B.model.lower (ρ.n l) (ρ.r m)) := by
  intro e n σ v ρ f a i
  obtain ⟨_,_,_,_,k⟩ := a.call.step
  have h := k.2.2.1 (R.left_pair _ _)
  simp only [R.left_pair,R.right_pair] at h
  obtain ⟨x,y,r,_,s,_,u⟩ := (a.reading i).member T
  rw [a.len.single r (a.read 0 (by decide) l (inside h.1.2).1),
    a.len.single s (a.read 1 (by decide) m (inside h.1.2).2)] at u
  exact u

include T in
theorem element : Interprets J Q (Rel R R.zero (num R l) (num R m))
    (fun ρ => F.B.model.upper (ρ.r l) (ρ.f m)) := by
  intro e n σ v ρ f a i
  obtain ⟨_,_,_,_,k⟩ := a.call.step
  have h := k.2.1 (R.left_pair _ _)
  simp only [R5TranslateVerified.Rel,R.left_pair,R.right_pair] at h
  obtain ⟨x,y,r,_,s,_,u⟩ := (a.reading i).element T
  rw [a.len.single r (a.read 1 (by decide) l (inside h.1.2).1),
    a.len.single s (a.read 2 le_rfl m (inside h.1.2).2)] at u
  exact u

theorem relation (r : Realizes J Q j) : Interprets J Q (Rel R (R.S (num R j)) (num R l) (num R m))
    (fun ρ => F.B.model.pred j (ρ.n l) (ρ.n m)) := by
  intro e n σ v ρ f a i
  obtain ⟨_,_,_,_,k⟩ := a.call.step
  have h := k.2.1 (R.left_pair _ _)
  simp only [R5TranslateVerified.Rel,R.left_pair,R.right_pair] at h
  exact r (a:=ρ.n l) (b:=ρ.n m) ((a.reading i).relation (R5TranslateEnd.S_ne R _)).2.2
    a.row a.sub a.len (a.read 0 (by decide) l (inside h.1.2).1) (a.read 0 (by decide) m (inside h.1.2).2)
end Interprets
end
end R5TranslateLow
