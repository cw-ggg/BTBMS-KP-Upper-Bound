import R5TRRestoreLower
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
open R5TRBooks (domain domainAt pos compareAt Lex)
open R5TRLastWord (Reads)
variable (facts : Facts M)
local notation "A" => frozen W f facts
local notation "tag₁" => stamp G (G.pair q tok)
local notation "start₀" => event G G.zero false
local notation "C₁" => R5TRLastWord.C f W facts
local notation "L₁" => R5TRLastWord.L f W facts

open R5TRLastWord (trunk measure cutRoot)
open R5TRPropagate (entry)

include facts in
theorem empty (c : Closed f s (addrAt R a j H i)) (src : f.At s a j k H) (l : i < count R a H) :
    entry R (body R a H i) (program pr_skip R (body R a H i)) = R.zero := by
  obtain ⟨_,z,t⟩ := c
  obtain rfl := R.succ_injective (z.symm.trans (rootAt facts src l).2.1)
  change program pr_rAt R _ = _
  rw [←(firstLaw R facts _).2.2.2,t]
  exact transfer facts R (P:=fun B _ => program pr_first B B.zero = B.zero)
    (by track_pr) (by intro _; action_std; rfl) R.zero

include facts in
theorem closedBody (c : Closed f s (addrAt R a j H i)) (src : f.At s a j k H) (l : i < count R a H)
    (w : D.Whole R p (addrAt R a j H i) (cropped R a H i) u)
    (g : D.Whole R (stop G) R.zero (R5TRClosed.key R (f.p.stateAt s) (addrAt R a j H i)) v) :
    G.col u (R.S R.zero) = stop G ∧ ∀ t, G.col u (R.S (R.S t)) = G.col v t := by
  let r := addrAt R a j H i
  let b := body R a H i
  let T := trunk R (f.p.stateAt s) r
  let cut := program pr_skip R b
  let P := cutRoot R b cut T
  have eq : P = cropped R a H i := by
    unfold P T r
    rw [R5TRLastWord.original facts src l]
  rw [←eq] at w
  have m (t) := (measure R facts b cut T t).2.2.2
  have z := (m R.zero).2.2.2 (empty facts c src l)
  refine ⟨R5TRLastWord.close f w (by simpa only [P,z] using (m R.zero).1),?_⟩
  intro t
  have zeroAdd := transfer facts R (P:=fun B n => add B B.zero n = n) (by track_pr)
    (by intro n; unfold add; action_std; omega) t
  have read : raw R P (R.S (R.S t)) = raw R T t := by simpa only [P,z,zeroAdd] using (m t).2.1
  obtain ⟨x,h,_⟩ := D.existsWhole R p r T
  refine (R5TRLastWord.rawEq f w h read).trans (loweredLetter (f:=f) facts h g ?_)
  intro n e lt
  obtain ⟨U,B,log,tip⟩ := beginLog f c
  have raw' := read.trans e
  rw [eq] at raw'
  change n < owner R r at lt
  rw [←show R.M.atIndex U 0 = r from tip] at lt
  obtain ⟨i,lt',_⟩ := childIndex facts log src l tip raw' lt
  exact (R.M.zero i).not_gt lt'
end
end R5TRRestore
