import R5TRPriceDrop
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRPrice
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open scoped R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R)
  {X : Type} {Γ : Ctx M X}

def Value (x : M.R) (n : M.N) := ∃ s a d, G.col x G.zero = mother G s a d ∧
    size R (f.p.stateAt s) a = n

theorem valueLow {x : X → M.R} {n : X → M.N} (r : Real Γ x) (t : Local.Num Γ n) :
    Simple Γ (fun w => Value f (x w) (n w)) := by
  unfold Value size
  rw [←f.p.pack]
  refine exN ?_
  intro _ _ _ i _ s
  refine exN ?_
  intro _ _ _ j _ a
  refine exR ?_
  intro _ _ _ k _ d
  have y := num ((j.trans k).num s)
  have b := num (k.num a)
  have p := i.trans (j.trans k)
  exact ((G.col_def (r.comp p) (Local.Num.const _)).eq (motherLow G y b (real d))).and
    ((appLow (R:=R) (program_pr pr_mass) ((f.stateLow y).pair G b)).eq (t.comp p))

open scoped Classical in
def cost (x : M.R) := if h : ∃ n, Value f x n then h.choose else G.zero

theorem costAt {x d : M.R} {s a : M.N} (h : G.col x G.zero = mother G s a d) :
    cost f x = size R (f.p.stateAt s) a := by
  have p : ∃ n, Value f x n := ⟨_,s,a,d,h,rfl⟩
  rw [cost,dif_pos p]
  obtain ⟨t,b,e,u,v⟩ := p.choose_spec
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (h.symm.trans u)
  exact v.symm

theorem costLow {x : X → M.R} (r : Real Γ x) : Local.Num Γ (fun w => cost f (x w)) := by
  constructor
  intro _ _ π i j t
  have h := r.comp i
  refine ((valueLow f h (num t)).or ((Simple.neg (exN (R:=fun w n => Value f (x (π w)) n)
    (fun _ m _ a => valueLow f (h.comp m) (num a)))).and ((Local.Num.const G.zero).eq (num t)))).congr ?_
  intro w
  constructor
  · rintro (⟨_,_,_,e,v⟩|⟨e,v⟩)
    · exact (costAt f e).trans v
    rw [cost,dif_neg e]; exact v
  intro e
  rw [←e,cost]
  split
  · next u => exact .inl u.choose_spec
  next u => exact .inr ⟨u,rfl⟩

theorem genuine (facts : Facts M) {x : M.R} (u : Static f x) :
    ∃ s a d c, x = name G s a (limit R c) d ∧
      program pr_column R (R.pair (f.p.stateAt s) a) = R.S c ∧
      cost f x = size R (f.p.stateAt s) a ∧ R.zero < cost f x := by
  obtain ⟨c,s,a,d,rfl,h⟩ := u
  have g := costAt f (x:=name G s a (limit R c) d) (sides G _ _).1
  exact ⟨_,_,_,_,rfl,h,g,g.symm ▸ pos facts h⟩

theorem history (facts : Facts M) {s L D : M.N} {A : M.R} (h : Log f s L D A)
    {i j : M.N} (lt : i < j) (l : j ≤ L) :
    size R (f.p.stateAt s) (R.M.atIndex D j) < size R (f.p.stateAt s) (R.M.atIndex D i) := by
  let m (k) := size R (f.p.stateAt s) (R.M.atIndex D k)
  have g : Geo.Fn R.M m := by
    unfold m size
    rw [R.p]
    exact (internal R (program_pr pr_mass)).comp
      ((R.M.K (f.p.stateAt s)).pair ((R.M.K D).idx R.M.idFn))
  let p (k : M.N) := i < k → k ≤ L → m k < m i
  have ad : Geo.Ad R.M p := ((R.M.K i).lt R.M.idFn).imp
    ((R.M.idFn.le (R.M.K L)).imp (g.lt (R.M.K (m i))))
  refine R.M.ind ad (fun a => (not_lt.mpr (R.M.zero i) a).elim) ?_ j lt l
  intro k ih t u
  have r := (R.M.next _ _).mp u
  have d : m (R.M.S k) < m k := step facts (h.2 k r).1
  rcases R.M.cleave t with v|v
  · exact d.trans (ih v r.le)
  rw [v]; exact d

end
end R5TRPrice
