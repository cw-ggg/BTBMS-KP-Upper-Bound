import R5TRSiblingBoundLocal
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRSiblingBound
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRAssembly.Request (allSlots)
open R5WCode Encodable Denumerable
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {facts : Facts M} {a : Start f facts} {r : Span a} {q tok d e : M.R} {s b u j : M.N}
  {X : Type} {Γ : Ctx M X} {x y z p α β : M.R} {k l i : M.N}
open R5TRSibling R5TRLastWord
open OmegaY.PTO.Gap.SetTree (Term)
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q tok
local notation "B" => Pools.row (R5TRSibling.pool a) q
local notation "O" => Pools.row (Request.pool a) q
local notation "D" => dictionary a.W f facts
open R5TRPrice (pr_cap cap covered)
open TBMS.Native (Expr Column)
variable {c : M.N}

/-- Use the same primitive recursive bound as the physical price. -/
theorem addressBound (facts : Facts M) (h : program pr_column R (R.pair s u) = R.S c) :
    u < R.S (R.pair (program pr_cap R s) s) := by
  have t := transfer facts R (P:=fun Z z =>
    program pr_column Z (Z.left z) = Z.S (Z.right z) →
      Z.right (Z.left z) < Z.S (Z.pair (program pr_cap Z (Z.left (Z.left z))) (Z.left (Z.left z))))
    (by track_pr) (by
      intro z
      action_std
      rw [some_iff,unpair (α:=Expr) (β:=Addr)]
      intro g
      have k := covered g
      simp only [R5TRPrice.addresses,List.mem_range,encode_ofNat] at k
      rw [show ec (ofNat Expr (U.left (RawModel.standardModel.left z))) = _ from encode_ofNat (α:=Expr) _] at k
      exact k) (R.pair (R.pair s u) c)
  simp only [R.left_pair,R.right_pair] at t
  exact t h

/-- The set of actual lengths at each time and address is a singleton or empty. -/
def LongAt (f : Frame path R) (s u j : M.N) := ∃ c,
  program pr_column R (R.pair (f.p.stateAt s) u) = R.S c ∧ M.pred lessIndex j (lengthAt f s u c)

theorem longLow (f : Frame path R) {s u j : X → M.N}
    (t : Local.Num Γ s) (v : Local.Num Γ u) (b : Local.Num Γ j) :
    Simple Γ (fun w => LongAt f (s w) (u w) (j w)) := by
  refine exN ?_
  intro _ _ _ m _ c
  have a := t.comp m
  have d := v.comp m
  have h := appLow (R:=R) (program_pr pr_column) ((f.stateLow a).pair G d)
  have k := blockLow f a d (num c) (appLow (R:=R) (program_pr pr_skip) (num c))
  have p := (h.eq ((num c).next G)).and ((b.comp m).lt (appLow (R:=R) (program_pr pr_length) k))
  simp only [Ground.pack,Ground.succ,f.p.pack,f.p.succ] at p
  exact p

theorem uniform (f : Frame path R) (facts : Facts M) (time : M.N) :
    ∃ L, ∀ s u c, s ≤ time → program pr_column R (R.pair (f.p.stateAt s) u) = R.S c →
      lengthAt f s u c ≤ L := by
  have each (s u : M.N) : ∃ k, ∀ j, M.pred lessIndex k j → ¬LongAt f s u j := by
    by_cases some : ∃ c, program pr_column R (R.pair (f.p.stateAt s) u) = R.S c
    · obtain ⟨c,e⟩ := some
      refine ⟨lengthAt f s u c,?_⟩
      rintro j l ⟨d,h,z⟩
      obtain rfl := R.succ_injective (e.symm.trans h)
      exact G.ar.linear.irrefl _ (G.ar.linear.trans _ _ _ l z)
    exact ⟨G.zero,fun _ _ ⟨c,h,_⟩ => some ⟨c,h⟩⟩
  have all (s) : ∃ k, ∀ j, M.pred lessIndex k j → ¬∃ u, LongAt f s u j := by
    obtain ⟨k,g⟩ := avoid G (fun a b => longLow f (Local.Num.const s) a b) (each s)
      (R.S (R.pair (program pr_cap R (f.p.stateAt s)) (f.p.stateAt s)))
    refine ⟨k,?_⟩
    rintro j l ⟨u,c,h,r⟩
    exact g _ l u (by rw [R.less]; exact addressBound facts h) ⟨c,h,r⟩
  obtain ⟨k,g⟩ := avoid G (fun a b => exN fun _ h _ u => longLow f (a.comp h) (num u) (b.comp h))
    all (R.M.S time)
  refine ⟨G.succ k,fun s u c l h => le_of_not_gt fun p => ?_⟩
  exact g _ (G.ar.lt_succ _) _ (by rw [R.less]; exact R.M.lt_next_iff.mpr l)
    ⟨u,c,h,by rwa [R.less]⟩

/-- Arbitrary frozen names cannot prevent escape in actual trajectory time. -/
theorem timeEscape (h : Stream G (B).has (B).lt z) (sign : G.edge (tokens a.W a.F) Q tok)
    (time : M.N) : ∃ k, ∀ j, k < j → ∀ s u e,
      G.col (G.col z j) G.zero = mother G s u e → time < s := by
  obtain ⟨L,t⟩ := uniform f facts time
  obtain ⟨_,_,lim⟩ := converge sign h
  obtain ⟨k,g⟩ := lim L
  refine ⟨k,fun j l s u e eq => lt_of_not_ge fun v => ?_⟩
  obtain ⟨_,_,_,src,r⟩ := R5TRBooks.source f (sourced (h.1 j))
  rw [src,aliasMother] at eq
  obtain ⟨rfl,rfl,rfl⟩ := motherInj eq
  exact (long (g _ l) src r).not_ge (t _ _ _ v r)
end
end R5TRSiblingBound
