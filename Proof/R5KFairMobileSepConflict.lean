import R5KFairMobileSepEmbed
import R5KFairMobileSepTree
set_option autoImplicit false
noncomputable section
namespace R5KFairMobileSep
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

variable {A : Type} {E : Relation A}

def args (e : ℕ → A) (a : A) (i : ℕ) :=
  if i = 1 then a else e (if i = 4 then 1 else if i = 5 then num 0 else if i = 6 then num 1 else 0)

theorem Copy.test_of_sep {e : ℕ → A} {a : A} (s : Copy E a e)
    (h : sentence.Real E (fun _ => True) (args e a) (fun _ _ => False)) :
    ∃ f, Graph.Surj E f (e 0) (e 1) := by
  rw [sentence,Source.sep_real fresh,real_select fresh] at h
  obtain ⟨f,d⟩ := h
  refine ⟨f,s.series.forces ?_⟩
  intro p; rw [d p,read _ ⟨_,s.full 0⟩]; rfl

open R5KFairMobile

theorem copy (i : ℕ) : Copy V (extra i) base :=
  ⟨fun _ _ h => ext h,fun _ _ h => Sum.inl.inj h,fun _ _ => Iff.rfl,by
    rintro (x|x) y h; exact ⟨x,rfl⟩; exact h.elim,fun _ => trivial⟩

theorem missing (i : ℕ) : Missing (args base (extra i)) matrix := by
  apply (sep_iff fresh).mp
  intro h
  obtain ⟨f,t⟩ := (copy i).test_of_sep h
  exact test f t

theorem failure (i : ℕ) : Failure (args base (extra i)) sentence :=
  .sep _ bounded_row fresh (missing i)

abbrev assignment (x : Obj) := args (fun j => out base j) x

variable {w : World} {o : OrderD} {ρ : Valuation} {k L : ℕ} {x : Obj}

theorem available_args (av : Avail w x) (i) : Avail w (assignment x i) := by
  unfold assignment args; split; exact av; exact ready _ _ _

theorem matched (av : Avail w x) (pt : ∃ p, decode x = .inr p) (k : ℕ) :
    ∃ i, Link k w (tr id true sentence).params (args base (extra i)) (assignment x) := by
  obtain ⟨u,s,_,b,d⟩ := (startBoard (k+1) w).back av
  rcases u with i|i
  · obtain ⟨_,e⟩ := pt; rw [e] at d; exact d.elim
  refine ⟨i,s,b,fun j _ => ?_⟩
  unfold assignment args; split
  · exact d
  simp only [out,atom,decode,Equiv.apply_symm_apply]; rfl

theorem actual (av : Avail w x) (pt : ∃ p, decode x = .inr p)
    (l : Lose o ρ w) (pay : Pay w (bank L (k+1))) (d : size sentence ≤ L) (b : size sentence < k) :
    ∃ v f, Step o ρ w v L k f ∧ No body o ρ v (tr (shift f ∘ assignment x) true sentence) ∧
      Trace body o ρ L k v (tr (shift f ∘ assignment x) true sentence) := by
  obtain ⟨i,j⟩ := matched av pt k
  obtain ⟨v,f,t,h⟩ := local_decision bounded_row fresh l pay (available_args av) d b
  exact ⟨v,f,t,(h _ j).1.mp ((residue_iff bounded_row fresh j).mp (missing i))⟩

open R5KLowerRestart.FairRun (X)

theorem pivot (l : Lose o ρ w) (pay : Pay w (bank L (k+1))) (d : size sentence ≤ L)
    (b : size sentence < k) : ∃ c ∈ w.S, ∃ v f, Step o ρ w v L k f ∧
      No body o ρ v (tr (shift f ∘ assignment (R5KFairMobile.cut c)) true sentence) ∧
      Trace body o ρ L k v (tr (shift f ∘ assignment (R5KFairMobile.cut c)) true sentence) := by
  obtain ⟨c,m,_⟩ := show Pay w (bank L (k+1)) from id pay
  exact ⟨c,m,actual (by simpa [Avail,R5KFairMobile.cut] using m) ⟨_,rfl⟩ l pay d b⟩

/-- Static slice only. The implication does not identify truth with the game labels. -/
theorem slice {B : Body} (low : Low B) (full : Full B) (v : World) (h : Tag → Prop)
    (c : X) (e : ℕ → Obj) (inj : Injective e) (fixed : ∀ i, (e i).2 = [])
    (mem : ∀ i j, B v h (e i) (e j) ↔ Mem R5KFairOrdinal.V i j)
    (down : ∀ x i, x.2 = [] → B v h x (e i) → ∃ j, e j = x)
    (ext : ∀ x y, (∀ t, B v h t x ↔ B v h t y) → x = y) :
    Copy (fun _ => B v h) (R5KFairMobile.cut c) e := by
  have b (i) (d) : Below (e i) d := by simp [Below,fixed]
  refine ⟨ext,inj,mem,?_,fun i => full _ _ _ _ (b i _)⟩
  intro x i t; apply down _ _ _ t
  apply List.eq_nil_iff_forall_not_mem.mpr
  exact fun d j => lt_irrefl d (low v h x _ d t (b i d) d j)

theorem wide (i : ℕ) : Wide (selected (args base (extra i)) matrix) := by
  have row (p) : Real (update (args base (extra i)) 0 p) matrix ↔
      ∃ j, Graph.Pair V p (base (num j)) (base (Y j)) :=
    (read _ ⟨_,(copy i).full 0⟩ p).trans ((copy i).series.correct p)
  refine ⟨?_,?_,?_⟩
  · intro j h; obtain ⟨_,_,_,_,_,r⟩ := (row _).mp h.2
    exact extra_not_double _ _ _ r
  · refine ⟨num 0,fun h => ?_⟩
    obtain ⟨j,h⟩ := (row _).mp h.2; exact no_pair _ _ h
  intro thin; obtain ⟨k,d⟩ := thin.bound
  let j := 2*(k+1)+1
  obtain ⟨p,r⟩ := pair_at j
  have a : selected (args base (extra i)) matrix (base p) :=
    ⟨trivial,(row _).mpr ⟨_,(copy i).pair r⟩⟩
  have e : Y j = R5KFairOrdinal.H (k+1) := by
    simp (disch := omega) [Y,j,show (2*(k+1)+1)/2=k+1 by omega]
  have u := R5KFairOrdinal.pair_iff.mp r
  rw [e,num,R5KFairOrdinal.dec_H,R5KFairOrdinal.dec_N] at u
  have t := d false true j (k+1) ⟨p,a,u⟩
  simp [R5KFairOrdinal.Close,j] at t
  omega
end R5KFairMobileSep
