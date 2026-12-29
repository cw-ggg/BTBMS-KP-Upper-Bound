import R5NewFixedGuard

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Low.Fixed
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation R5TranslateVerified
open R5TranslateLow
open R5UpperChecker (emit put)
open GapStudy.RealClock.Syntax (clock cut edge)
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {t : Obj D}
    {L : Obj D → Obj D → Prop} {y g u v : Obj D} {p q x i : M.N}
variable {R} {T : Tags R A B V t} {e : M.N} {ρ τ : ThreeSort.Env A.view} {j : ℕ}

theorem step (h : Call R e p) : ∃ n l, p<n ∧ R5TranslateLow.Forest R l n ∧ Step R n l e p := by
  obtain ⟨n,l,b,t,r⟩ := h.closed
  exact ⟨n,l,b,r,r _ b h.syn.1 _ t.1 t.2⟩

omit [Zero M.N] in
theorem bounds {a b c : M.N} (h : MaxEq a b c) : a≤c ∧ b≤c := by
  rcases h with ⟨m,rfl⟩|⟨m,rfl⟩
  · exact ⟨le_rfl,le_of_not_gt m⟩
  exact ⟨m.le,le_rfl⟩

theorem inside {a b c : M.N} (h : MaxEq (R.S a) (R.S b) c) : a<c ∧ b<c := by
  rw [R.s] at h
  exact ⟨(R.M.next _ _).mp (bounds h).1,(R.M.next _ _).mp (bounds h).2⟩
def Binder (R : RawModel M.pred) (j : ℕ) (p q : M.N) :=
  (j=0 ∧ ∃x, p=ex R 5 x q) ∨ (j=1 ∧ p=ex R 6 R.zero q) ∨
    (j=2 ∧ ∃x, x≠R.zero ∧ p=ex R 6 x q)

theorem quant (h : Call R e p) (u : Binder R j p q) :
    j≤2 ∧ (∃b l, Quant R j b l e p q) ∧ Call R (bind R j e (fresh R q)) q := by
  obtain ⟨b,l,a,t,r⟩ := h.closed
  have k := r _ a h.syn.1 _ t.1 t.2
  have w : j≤2 ∧ Quant R j b l e p q ∧ R5UpperTranslation.Child R p q := by
    have c := (children R h.syn).2.2
    rcases u with ⟨rfl,x,rfl⟩|⟨rfl,rfl⟩|⟨rfl,x,m,rfl⟩
    · have y := k.2.2.2.2.2.1 (R.left_pair _ _)
      have z := c (.inl (R.left_pair _ _))
      simp only [ex,R.right_pair] at y z
      exact ⟨by decide,y,z⟩
    · have y := k.2.2.2.2.2.2 (R.left_pair _ _)
      have z := c (.inr (R.left_pair _ _))
      simp only [ex,R.right_pair,R.left_pair] at y
      simp only [ex,R.right_pair] at z
      exact ⟨by decide,y.1 trivial,z⟩
    have y := k.2.2.2.2.2.2 (R.left_pair _ _)
    have z := c (.inr (R.left_pair _ _))
    simp only [ex,R.right_pair,R.left_pair] at y
    simp only [ex,R.right_pair] at z
    exact ⟨by decide,y.2 m,z⟩
  obtain ⟨m,y,c⟩ := w
  exact ⟨m,⟨b,l,y⟩,h.syn.child R c,b,l,c.1.trans a,y.2.2.2.1,r⟩

def Shift (T : Tags R A B V t) (ρ τ : ThreeSort.Env A.view) (j : ℕ) (u : Obj D) :=
  value T τ j 0 = u ∧ (∀ i, value T τ j (i+1) = value T ρ j i) ∧
    ∀ k, k≤2 → k≠j → ∀ i, value T τ k i = value T ρ k i

theorem successor_ne (R : RawModel M.pred) (x : M.N) : R.S x ≠ R.zero := by
  rw [R.s,R.z]
  exact ((R.M.zero x).trans_lt (R.M.lt_next x)).ne'

namespace ReadsAt
variable (a : ReadsAt T F e p y ρ)
include a in
theorem down (h : Call R e q) (d : dep R q ≤ dep R p) (w : width R q ≤ width R p) :
    ReadsAt T F e q y ρ := by
  refine ⟨h,a.row,fun i hi => a.region i (hi.trans_le w),?_⟩
  intro k l i hi
  obtain ⟨u,v⟩ := a.slot k l i (hi.trans_le w)
  rw [R.s] at u ⊢
  exact ⟨((R.M.next _ _).mpr (R.M.lt_next_iff.mpr d)).trans_lt u,v⟩

theorem negative (h : ReadsAt T F e (neg R q) y ρ) : ReadsAt T F e q y ρ := by
  obtain ⟨_,_,_,_,k⟩ := step h.call
  have t := k.2.2.2.1 (R.left_pair _ _)
  simp only [neg,R.right_pair] at t
  exact h.down h.call.neg.1 t.2.1.symm.le t.2.2.1.symm.le

theorem conjunction (h : ReadsAt T F e (Con R p q) y ρ) :
    ReadsAt T F e p y ρ ∧ ReadsAt T F e q y ρ := by
  obtain ⟨_,_,_,_,k⟩ := step h.call
  have t := k.2.2.2.2.1 (R.left_pair _ _)
  simp only [Con,R.right_pair,R.left_pair] at t
  obtain ⟨l,r⟩ := bounds t.2.2.1
  obtain ⟨w,z⟩ := bounds t.2.2.2.1
  exact ⟨h.down h.call.and.1 l w,h.down h.call.and.2.1 r z⟩

theorem arrow (h : ReadsAt T F e (imp R p q) y ρ) :
    ReadsAt T F e p y ρ ∧ ReadsAt T F e q y ρ :=
  ⟨h.negative.conjunction.1,h.negative.conjunction.2.negative⟩

include a in
theorem extend (h : Binder R j p q) (r : Shift T ρ τ j u)
    (new : j=2 → A.region t (τ.f 0)) (ap : Write B F y (fresh R q) u v) :
    ReadsAt T F (bind R j e (fresh R q)) q v τ := by
  obtain ⟨_,⟨_,_,k⟩,c⟩ := quant a.call h
  have upd := k.2.2.1.2
  have prev (i) (hi : num R (i+1) < width R q) : num R i < width R q := by
    apply lt_trans _ hi
    rw [R5UpperTranslation.num,R.s]
    exact R.M.lt_next _
  refine ⟨c,ap.1,?_,?_⟩
  · intro i l
    by_cases d : j=2
    · subst j
      cases i with
      | zero => exact new rfl
      | succ i =>
        rw [show τ.f (i+1) = ρ.f i from T.injY (r.2.1 i)]
        exact a.region i ((prev _ l).trans_le k.2.1.symm.le)
    rw [show τ.f i = ρ.f i from T.injY (r.2.2 2 le_rfl (Ne.symm d) i)]
    exact a.region i (l.trans_le k.2.1.symm.le)
  intro b hb i hi
  have g : if j=b then (dest R b (bind R j e (fresh R q)) R.zero = fresh R q ∧
       ∀i, i<width R q → dest R b (bind R j e (fresh R q)) (R.S i) = dest R b e i)
      else (∀i, i<width R q → dest R b (bind R j e (fresh R q)) i = dest R b e i) := by
    rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with rfl|rfl|rfl
    · exact upd.1
    · exact upd.2.1
    exact upd.2.2
  have lt : R.S (dep R q) < fresh R q := by unfold fresh; rw [R.s]; exact R.M.lt_next _
  have old (i) (l : num R i < width R q) : R.S (dep R q) < dest R b e (num R i) ∧
      Pool.look F false v (natObj D (dest R b e (num R i))) (value T ρ b i) := by
    have l' := l.trans_le k.2.1.symm.le
    obtain ⟨m,z⟩ := a.slot b hb i l'
    rw [k.1] at m
    refine ⟨lt.trans m,ap.keep m.ne ?_ z⟩
    rcases (show b=0 ∨ b=1 ∨ b=2 by omega) with rfl|rfl|rfl
    · exact T.num_in _
    · exact T.real _
    exact T.family _ (a.region i l')
  split at g
  · subst b
    cases i with
    | zero => rw [R5UpperTranslation.num,g.1,r.1]; exact ⟨lt,ap.2.2⟩
    | succ i => rw [R5UpperTranslation.num,g.2 _ (prev i hi),r.2.1]; exact old i (prev _ hi)
  next ne => rw [g _ hi,r.2.2 _ hb (Ne.symm ne)]; exact old i hi

include a in
theorem number (x : M.N) (h : Binder R 0 p q) (z : Write B F y (fresh R q) (T.N x) v) :
    ReadsAt T F (bind R 0 e (fresh R q)) q v (ρ.bind .num x) := by
  refine a.extend h ⟨rfl,fun _ => rfl,?_⟩ (by intro; contradiction) z
  intro b l ne i
  rcases (show b=1 ∨ b=2 by omega) with rfl|rfl <;> rfl

theorem real (a : ReadsAt T F e (allF R 1 q) y ρ) (x : A.view.R)
    (z : Write B F y (fresh R q) (T.X x) v) :
    ReadsAt T F (bind R 1 e (fresh R q)) q v (ρ.bind .real x) := by
  refine a.extend (j:=1) (.inr (.inl ⟨rfl,rfl⟩)) ⟨rfl,fun _ => rfl,?_⟩ (by intro; contradiction) z
  intro b l ne i
  rcases (show b=0 ∨ b=2 by omega) with rfl|rfl <;> rfl

theorem family (a : ReadsAt T F e (allF R 2 q) y ρ) (f : A.view.F) (mf : A.region t f)
    (z : Write B F y (fresh R q) (T.Y f) v) :
    ReadsAt T F (bind R 2 e (fresh R q)) q v (ρ.top f) := by
  refine a.extend (j:=2) (.inr (.inr ⟨rfl,_,successor_ne R R.zero,rfl⟩))
    ⟨rfl,fun _ => rfl,?_⟩ (fun _ => mf) z
  intro b l ne i
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> rfl

theorem top (a : ReadsAt T F e (someF R q) y ρ) (f : A.view.F) (mf : A.region t f)
    (z : Write B F y (fresh R (neg R q)) (T.Y f) v) :
    ReadsAt T F (bind R 2 e (fresh R (neg R q))) q v (ρ.top f) :=
  (a.negative.family f mf z).negative

end ReadsAt
end R5NewClock.Proof.Low.Fixed
