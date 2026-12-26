import R5TRRestoreProbe
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRRestore
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

open R5TRNeighbors
open R5TRPropagate (event limit Table)
variable {f} {tok u v γ α β : M.R}

section
omit [LinearOrder M.N] [Zero M.N]

def Comparable (A B : Axis M) (x u y v : M.R) :=
  A.lt x y ∧ B.lt u v ∨ x = y ∧ u = v ∨ A.lt y x ∧ B.lt v u

abbrev leading (G : Ground M) (x : M.R) := G.pair (G.numeral G.zero) x
abbrev offsetsAxis (G : Ground M) := sum G (numbers G) (numbers G)
abbrev base (D : Frozen G) := sum G D.names (offsetsAxis G)

inductive Match (D : Frozen G) (γ : M.R) : M.R → M.R → Prop
  | old (a : M.R) (h : D.names.has a) (l : D.names.lt a γ) : Match D γ (leading G a) (leading G a)
  | host : Match D γ (embed G (stop G)) (leading G γ)
  | high (i : M.N) : Match D γ (embed G (embed G (G.numeral (G.succ i)))) (embed G (G.numeral i))

theorem leftLt {A B : Axis M} (h : A.has x) (l : A.lt x y) :
    (sum G A B).lt (leading G x) (leading G y) := .inl ⟨⟨_,h,rfl⟩,.inr ⟨_,_,l,rfl,rfl⟩⟩

theorem cross {A B : Axis M} (h : A.has x) (k : B.has y) :
    (sum G A B).lt (leading G x) (embed G y) := .inl ⟨⟨_,h,rfl⟩,.inl ⟨_,k,rfl⟩⟩

theorem numLt (h : M.pred lessIndex i j) : (numbers G).lt (G.numeral i) (G.numeral j) :=
  ⟨_,_,rfl,rfl,h⟩

theorem nextLt (h : M.pred lessIndex i j) : M.pred lessIndex (G.succ i) (G.succ j) := by
  rcases Words.triN G (G.succ i) j with t|t|t
  · exact G.ar.linear.trans _ _ _ t (G.ar.lt_succ _)
  · rw [t]; exact G.ar.lt_succ _
  exact ((G.ar.succ _ _).mpr h t).elim

theorem compared (g : D.names.has γ) (l : Match D γ x u) (r : Match D γ y v) :
    Comparable (base D) (labelAxis D) x u y v := by
  have low : (offsetsAxis G).has (stop G) := .inl ⟨_,⟨_,rfl⟩,rfl⟩
  have high (i) : (offsetsAxis G).has (embed G (G.numeral i)) := .inr ⟨_,⟨_,rfl⟩,rfl⟩
  have lift {i j} (e : M.pred lessIndex i j) : (base D).lt (embed G (embed G (G.numeral (G.succ i))))
      (embed G (embed G (G.numeral (G.succ j)))) :=
    raiseLt (high _) (high _) (raiseLt ⟨_,rfl⟩ ⟨_,rfl⟩ (numLt (nextLt e)))
  cases l <;> cases r
  · rename_i a ha _ b hb _
    rcases D.paid.order.tri _ _ ha hb with e|rfl|e
    · exact .inl ⟨leftLt ha e,leftLt ha e⟩
    · exact .inr (.inl ⟨rfl,rfl⟩)
    exact .inr (.inr ⟨leftLt hb e,leftLt hb e⟩)
  · rename_i h e; exact .inl ⟨cross h low,leftLt h e⟩
  · rename_i h _ _; exact .inl ⟨cross h (high _),cross h ⟨_,rfl⟩⟩
  · rename_i h e; exact .inr (.inr ⟨cross h low,leftLt h e⟩)
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inl ⟨raiseLt low (high _) (cross ⟨_,rfl⟩ ⟨_,rfl⟩),cross g ⟨_,rfl⟩⟩
  · rename_i h _; exact .inr (.inr ⟨cross h (high _),cross h ⟨_,rfl⟩⟩)
  · exact .inr (.inr ⟨raiseLt low (high _) (cross ⟨_,rfl⟩ ⟨_,rfl⟩),cross g ⟨_,rfl⟩⟩)
  · rename_i i j
    rcases Words.triN G i j with e|rfl|e
    · exact .inl ⟨lift e,raiseLt ⟨_,rfl⟩ ⟨_,rfl⟩ (numLt e)⟩
    · exact .inr (.inl ⟨rfl,rfl⟩)
    exact .inr (.inr ⟨lift e,raiseLt ⟨_,rfl⟩ ⟨_,rfl⟩ (numLt e)⟩)

inductive Up (G : Ground M) (P : M.R → M.R → Prop) : M.R → M.R → Prop
  | nil : Up G P (stop G) (stop G)
  | more {x u : M.R} (h : P x u) : Up G P (embed G x) (embed G u)

def Fits (A B : Axis M) (P : M.R → M.R → Prop) :=
  (∀ {x u}, P x u → A.has x ∧ B.has u) ∧ ∀ {x u y v}, P x u → P y v → Comparable A B x u y v

theorem liftFits {A B : Axis M} {P : M.R → M.R → Prop} (s : Fits A B P) :
    Fits (sum G (point G) A) (sum G (point G) B) (Up G P) := by
  constructor
  · intro x u h
    cases h with
    | nil => exact ⟨.inl ⟨_,rfl,rfl⟩,.inl ⟨_,rfl,rfl⟩⟩
    | more a => exact ⟨.inr ⟨_,(s.1 a).1,rfl⟩,.inr ⟨_,(s.1 a).2,rfl⟩⟩
  intro x u y v l r
  cases l <;> cases r
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · rename_i a; exact .inl ⟨cross rfl (s.1 a).1,cross rfl (s.1 a).2⟩
  · rename_i a; exact .inr (.inr ⟨cross rfl (s.1 a).1,cross rfl (s.1 a).2⟩)
  rename_i a _ _ b
  obtain ⟨p,q⟩ := s.1 a
  obtain ⟨c,d⟩ := s.1 b
  rcases s.2 a b with ⟨m,n⟩|⟨rfl,rfl⟩|⟨m,n⟩
  · exact .inl ⟨raiseLt p c m,raiseLt q d n⟩
  · exact .inr (.inl ⟨rfl,rfl⟩)
  exact .inr (.inr ⟨raiseLt c p m,raiseLt d q n⟩)

abbrev Paired (D : Frozen G) (γ : M.R) := Up G (Up G (Match D γ))

theorem fits (h : D.names.has γ) : Fits (colors D) D.alphabet (Paired D γ) := by
  apply liftFits
  apply liftFits
  refine ⟨?_,fun a b => compared h a b⟩
  intro x u e
  cases e with
  | old a ha => exact ⟨.inl ⟨_,ha,rfl⟩,.inl ⟨_,ha,rfl⟩⟩
  | host => exact ⟨.inr ⟨_,.inl ⟨_,⟨_,rfl⟩,rfl⟩,rfl⟩,.inl ⟨_,h,rfl⟩⟩
  | high => exact ⟨.inr ⟨_,.inr ⟨_,⟨_,rfl⟩,rfl⟩,rfl⟩,.inr ⟨_,⟨_,rfl⟩,rfl⟩⟩

theorem preserves (h : D.names.has γ) (l : Paired D γ x u) (r : Paired D γ y v) :
    (x = y → u = v) ∧ ((colors D).lt x y → D.alphabet.lt u v) := by
  have s := fits h
  have a := (s.1 l).1
  have b := (s.1 r).1
  have O := (colorsPaid D).order
  rcases s.2 l r with ⟨e,d⟩|⟨rfl,rfl⟩|⟨e,d⟩
  · exact ⟨by rintro rfl; exact (O.irrefl _ a e).elim,fun _ => d⟩
  · exact ⟨fun _ => rfl,fun t => (O.irrefl _ a t).elim⟩
  exact ⟨by rintro rfl; exact (O.irrefl _ a e).elim,fun t => (O.irrefl _ a (O.trans _ _ _ a b a t e)).elim⟩
end
end
end R5TRRestore
