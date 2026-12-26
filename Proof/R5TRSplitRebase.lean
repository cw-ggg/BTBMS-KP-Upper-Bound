import R5TRSplitTape
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRSplit
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame
open OmegaY.PTO.Gap.SetTree (Term)
open scoped Classical
variable {M : Model} {G : Ground M} {A B : Axis M}
  {X : Type} {Γ : Ctx M X}

/-- A functional relation only on the indicated source alphabet. -/
structure Change (A B : Axis M) (p : M.R → M.R → Prop) : Prop where
  one : ∀ x, A.has x → ∃! y, p x y
  mem : ∀ x y, A.has x → p x y → B.has y
  strict : ∀ x y u v, A.has x → A.has y → p x u → p y v → A.lt x y → B.lt u v

variable (G)

def extend (p : M.R → M.R → Prop) (x y : M.R) :=
  (∃ a, G.pair (G.numeral G.zero) a = x ∧ x = y) ∨
  ∃ a b, embed G a = x ∧ embed G b = y ∧ p a b

theorem apart (a b) : G.pair (G.numeral G.zero) a ≠ embed G b :=
  fun e => G.ar.succ_ne _ (G.numeral_inj (G.pair_eq e.symm).1)

theorem extendChange (C : Axis M) {p : M.R → M.R → Prop} (u : Change A B p) :
    Change (sum G C A) (sum G C B) (extend G p) := by
  have l {x y} (a : (tagged G C (G.numeral G.zero)).has x) (b : extend G p x y) : x = y := by
    rcases b with ⟨_,_,e⟩|⟨_,_,e,_⟩
    · exact e
    obtain ⟨_,_,rfl⟩ := a
    exact (apart G _ _ e.symm).elim
  have r {x y} (b : extend G p (embed G x) y) : ∃ t, embed G t = y ∧ p x t := by
    rcases b with ⟨_,e,_⟩|⟨_,t,e,f,q⟩
    · exact (apart G _ _ e).elim
    obtain rfl := (G.pair_eq e).2
    exact ⟨t,f,q⟩
  constructor
  · rintro x (a|⟨j,b,rfl⟩)
    · exact ⟨x,.inl ⟨_,a.choose_spec.2,rfl⟩,fun _ v => (l a v).symm⟩
    obtain ⟨t,q,h⟩ := u.one j b
    refine ⟨_,.inr ⟨_,_,rfl,rfl,q⟩,fun y v => ?_⟩
    obtain ⟨t',rfl,e⟩ := r v
    rw [h _ e]
  · rintro x y (a|⟨j,b,rfl⟩) v
    · exact .inl ((l a v) ▸ a)
    obtain ⟨t,rfl,h⟩ := r v
    exact .inr ⟨_,u.mem _ _ b h,rfl⟩
  rintro x y z w _ _ f g (⟨a,⟨j,b,rfl⟩|h⟩|⟨⟨i,a,rfl⟩,⟨j,b,rfl⟩,h⟩)
  · obtain rfl := l a f
    obtain ⟨t,rfl,k⟩ := r g
    exact .inl ⟨a,.inl ⟨_,u.mem _ _ b k,rfl⟩⟩
  · obtain ⟨i,j,v,eq,w'⟩ := h
    obtain rfl := l a f
    rcases g with ⟨_,_,rfl⟩|⟨_,_,e,_⟩
    · exact .inl ⟨a,.inr ⟨_,_,v,eq,w'⟩⟩
    exact (apart G _ _ (w'.trans e.symm)).elim
  obtain ⟨s,rfl,h₁⟩ := r f
  obtain ⟨t,rfl,h₂⟩ := r g
  exact .inr ⟨⟨_,u.mem _ _ a h₁,rfl⟩,⟨_,u.mem _ _ b h₂,rfl⟩,_,_,
    u.strict _ _ _ _ a b h₁ h₂ ((tagLt G A _ _ _).mp h),rfl,rfl⟩

theorem extendLow {p : X → M.R → M.R → Prop} {x y : X → M.R}
    (a : Real Γ x) (b : Real Γ y)
    (d : ∀ {Y} {Δ : Ctx M Y} {π : Y → X}, Map Δ Γ π → ∀ {u v}, Real Δ u → Real Δ v →
      Simple Δ (fun i => p (π i) (u i) (v i))) : Simple Γ (fun i => extend G (p i) (x i) (y i)) := by
  refine (exR ?_).or (exR ?_)
  · exact fun _ k _ t => (((Real.const _).pair G (real t)).eq (a.comp k)).and
      ((a.comp k).eq (b.comp k))
  intro _ _ _ k _ u
  refine exR ?_
  intro _ _ _ h _ v
  have e := k.trans h
  exact (((Real.const _).pair G (real (h.real u))).eq (a.comp e)).and
    ((((Real.const _).pair G (real v)).eq (b.comp e)).and (d e (real (h.real u)) (real v)))

variable [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)

/-- Preserve the low segment, including the mother's zero. The upper
segment starts at the physical origin of the child. -/
def shiftBy (l n : M.N) := if M.pred lessIndex l n then
  embed G (G.numeral (program pr_sub R (G.pack n l))) else G.pair (G.numeral G.zero) (G.numeral n)

def offsets (l : M.N) (x y : M.R) := ∃ n, G.numeral n = x ∧ shiftBy G R l n = y

theorem offsetsLow {l : X → M.N} {x y : X → M.R} (s : Local.Num Γ l)
    (a : Real Γ x) (b : Real Γ y) : Simple Γ (fun i => offsets G R (l i) (x i) (y i)) := by
  refine exN ?_
  intro _ _ _ k _ i
  have n := num i
  have t := s.comp k
  have d := appLow (R:=R) (program_pr pr_sub) (n.pair G t)
  exact ((n.numeral G).eq (a.comp k)).and ((branch (t.lt n)
    ((Real.const _).pair G (d.numeral G)) ((Real.const _).pair G (n.numeral G))).eq (b.comp k))

theorem subMono (facts : Facts M) {l n k : M.N} (a : l < n) (b : n < k) :
    sub R n l < sub R k l := by
  have t := transfer facts R (P:=fun B z => B.left z < B.left (B.right z) →
      B.left (B.right z) < B.right (B.right z) →
      sub B (B.left (B.right z)) (B.left z) < sub B (B.right (B.right z)) (B.left z))
    (by track_pr) (by intro z; unfold sub; action_std; omega) (R.pair l (R.pair n k))
  simp only [R.left_pair,R.right_pair] at t
  exact t a b

variable {G R} {m : ℕ} {path : R5TRClock.Path m G} (f : Frame path R)

include f in
theorem offsetChange (facts : Facts M) (l : M.N) :
    Change (numbers G) (sum G (numbers G) (numbers G)) (offsets G R l) := by
  constructor
  · rintro _ ⟨n,rfl⟩
    refine ⟨_,⟨n,rfl,rfl⟩,?_⟩
    rintro y ⟨k,v,rfl⟩
    rw [G.numeral_inj v]
  · rintro _ _ _ ⟨n,rfl,rfl⟩
    unfold shiftBy
    split
    · exact .inr ⟨_,⟨_,rfl⟩,rfl⟩
    exact .inl ⟨_,⟨_,rfl⟩,rfl⟩
  rintro _ _ _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩ ⟨n,k,a,b,e⟩
  obtain rfl := G.numeral_inj a
  obtain rfl := G.numeral_inj b
  unfold shiftBy
  split <;> rename_i t
  · rw [if_pos (G.ar.linear.trans _ _ _ t e)]
    refine .inr ⟨⟨_,⟨_,rfl⟩,rfl⟩,⟨_,⟨_,rfl⟩,rfl⟩,_,_,⟨_,_,rfl,rfl,?_⟩,rfl,rfl⟩
    unfold Ground.pack
    rw [f.p.pack,R.less]
    rw [R.less] at t e
    exact subMono R facts t e
  split
  · exact .inl ⟨⟨_,⟨_,rfl⟩,rfl⟩,.inl ⟨_,⟨_,rfl⟩,rfl⟩⟩
  exact .inl ⟨⟨_,⟨_,rfl⟩,rfl⟩,.inr ⟨_,_,⟨_,_,rfl,rfl,e⟩,rfl,rfl⟩⟩
end
end R5TRSplit
