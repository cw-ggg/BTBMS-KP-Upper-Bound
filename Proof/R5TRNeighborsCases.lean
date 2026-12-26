import R5TRNeighborsLocate
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRNeighbors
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

variable {f} {A tag : M.R} {L U : M.N}
open R5TRPrice (cost costAt history dropAt)
variable {tok u v γ : M.R}

def fourth (G : Ground M) (v : M.R) := G.col (G.col (G.col (G.col v G.one) G.one) G.one) G.zero

include f in
theorem fourthAt (y : M.R) : fourth G (price G y) = G.col y (three R) := by
  simp only [fourth,price,R5TRSplit.initial,(R5TRBooks.sides G _ _).2,(R5TRBooks.sides G _ _).1]
  unfold Ground.succ Ground.zero three two
  rw [f.p.succ,f.p.zero]

/-- A strict subblock of the closed base of the actual log. -/
def ClosedPair (f : Frame path R) (x y : M.R) := ∃ s a b E B D A,
    G.col x G.zero = mother G s b (data G 0 E B) ∧ Log f s 0 E B ∧ R.M.atIndex E 0 = b ∧
    G.col y G.zero = mother G s a (data G 0 D A) ∧ Log f s 0 D A ∧ R.M.atIndex D 0 = a ∧
    ∃ L j H k i, Log f s L D A ∧ f.At s (R.M.atIndex D L) j k H ∧
      i < count R (R.M.atIndex D L) H ∧ b = addrAt R (R.M.atIndex D L) j H i

/-- Keep the actual second slot and the original log prefix, up to
and including the paid link. -/
def OldPair (f : Frame path R) (γ x y : M.R) := ∃ s L U A j k H i r J E B C V,
    let a := R.M.atIndex U L
    let b := addrAt R a j H i
    Log f s L U A ∧ f.At s a j k H ∧ i < count R a H ∧ r < L ∧ G.col A r = γ ∧
    f.At s b (R.S R.zero) (owner R (R.M.atIndex U r)) J ∧ Step f s (R.M.atIndex U r) b ∧
    Prefix R G (R.M.S r) U C A V ∧ Prefix R G r U E A B ∧
    R.M.atIndex E (R.M.S r) = b ∧ G.col B r = γ ∧
    G.col x G.zero = mother G s b (data G (R.M.S r) E B) ∧
    G.col y G.zero = mother G s (R.M.atIndex U (R.M.S r)) (data G (R.M.S r) C V)

theorem closedPair (facts : Facts M) (log : Log f s L U A)
    (src : f.At s (R.M.atIndex U L) j k H) (lt : i < count R (R.M.atIndex U L) H)
    (eq : G.col q z = G.pair (Rows.key G (G.col q z)) (name G s (R.M.atIndex U L) j (data G L U A)))
    (cl : Closed f s (addrAt R (R.M.atIndex U L) j H i)) :
    ∃ x y, Located f q (G.pair (G.col q z) (G.numeral i)) x ∧ ClosedPair f x y ∧ cost f x < cost f y := by
  let b := addrAt R (R.M.atIndex U L) j H i
  obtain ⟨E,B,child,tip⟩ := beginLog f cl
  let x := name G s b G.zero (data G 0 E B)
  let y := name G s (R.M.atIndex U 0) G.zero (data G 0 U A)
  have base := log.prefix (R.M.zero L) (E:=U) (B:=A) ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  refine ⟨x,y,⟨_,_,_,_,_,_,_,_,_,eq,src,lt,rfl,aliasMother ..,?_⟩,
    ⟨_,_,_,_,_,_,_,aliasMother ..,child,tip,aliasMother ..,base,rfl,_,_,_,_,_,log,src,lt,rfl⟩,?_⟩
  · rintro _ _ ⟨_,_,_,_,r,h,_,l,_⟩
    rw [show G.col x G.zero = _ from aliasMother ..] at h
    have u := (dataInj (motherInj h).2.2).1
    exact (not_lt.mpr (R.M.zero r) (l.trans_eq u.symm)).elim
  obtain ⟨_,_,_,entry,res,_⟩ := rootAt facts src lt
  rw [costAt f (x:=x) (aliasMother ..),costAt f (x:=y) (aliasMother ..)]
  have down := dropAt facts (f.p.valid s) entry res
  rcases (R.M.zero L).eq_or_lt with a|a
  · rw [a]; exact down
  exact down.trans (history f facts log a le_rfl)
end
end R5TRNeighbors
