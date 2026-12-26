import R5TRNestHit
import R5TRNestPeel
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000
namespace R5TRNest
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRBooks
noncomputable section
open R5TRPropagate R5WCode R5TRFibres
variable {M : Model} {G : Ground M} {W : Window G} {F : M.F}
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} (facts : Facts M)
variable {s L D i j n : M.N} {A x b : M.R}
variable {k : M.N} {H C : M.F} {P : Axis M}
local notation "t" => event G (R.S k) false
local notation "N" => R.S (R.S k)

def Aim (f : Frame path R) (s D k : M.N) (b : M.R) (j i : M.N) :=
  b = absent G ∨ j < i ∧ ∃ r,
    runs R (f.p.stateAt s) (R.S (R.S k)) (R.M.atIndex D i) r = R.S (R.M.atIndex D j)

def Retained (W : Window G) (H : M.F) (f : Frame path R) (s D k : M.N) (A b : M.R) (j i : M.N) :=
  Aim f s D k b j i ∧ ∃ E B y, Prefix R G i D E A B ∧
    G.col y G.zero = mother G s (R.M.atIndex D i) (data G i E B) ∧
    InUnion W H (event G (R.S k) false) y

theorem retainedLow (W : Window G) (H : M.F) (f : Frame path R) (s D k : M.N) (A b : M.R) (j : M.N) :
    Simple (numCtx M) (Retained W H f s D k A b j) := by
  have a := num (numId M)
  have d := idxLow f (Local.Num.const D) a
  refine Simple.and (Simple.or (Simple.eqR (OmegaY.PTO.Gap.SetTree.Term.const _) (OmegaY.PTO.Gap.SetTree.Term.const _)) (Simple.and ?_ (exN ?_))) (exN ?_)
  · simp only [←R.less]; exact (Local.Num.const _).lt a
  · intro _ _ _ p _ r
    have u := ((Local.Num.const (R.pair (f.p.stateAt s) (R.S (R.S k)))).pair G (d.comp p)).pair G (num r)
    have z := (appLow (R:=R) (program_pr pr_walk) u).eq (Local.Num.const (R.S (R.M.atIndex D j)))
    unfold Ground.pack at z
    rw [f.p.pack] at z
    exact z
  intro _ _ _ p _ e
  refine exR ?_
  intro _ _ _ z _ w
  refine exR ?_
  intro _ _ _ v _ y
  have r := z.trans v
  have u := p.trans r
  have l := num (r.num e)
  have m := real (v.real w)
  have o := real y
  have i' := a.comp u
  exact (prefixLow f i' (Local.Num.const _) l (Real.const _) m).and
    (((G.col_def o (Local.Num.const G.zero)).eq (motherLow G (Local.Num.const _) (d.comp u)
      (dataLow G i' l m))).and (unionLow W (OmegaY.PTO.Gap.SetTree.Term.const _) (Real.const _) o))

theorem fromFamily (l : Log f s L D A) (hi : i < L) {q tok : M.R}
    (z : G.col A i = stamp G (G.pair q tok)) (sel : Family W H t q) (aim : Aim f s D k b j i) :
    Retained W H f s D k A b j i := by
  obtain ⟨_,E,B,p,u⟩ := l.2 i hi
  rw [z] at u
  obtain ⟨_,_,r,h,x',_,_,e,g,_⟩ := sentOfStamp f u
  obtain ⟨rfl,rfl⟩ := G.pair_eq e
  obtain ⟨y,w,v⟩ := sel r
  refine ⟨aim,E,B,y,p,?_,v⟩
  rw [w,Register.mom,g,name,(Rows.fields _ _ _).2]
end
end R5TRNest
