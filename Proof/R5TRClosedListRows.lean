import R5TRClosedListFirst
import R5TRClosedKeysBase
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedList
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRAlignment.Frame R5TRRegistration R5TRClock
open R5TRSplit (startAt total part)
open R5TRLastWord (trunk)
open R5UpperKernel (weakIndex weak_test)
open R4Validity (enc)
open TBMS.Native (Expr ExprLt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R)
open R5TRClosed (shape key pr_norm pool compareAt record firstPool)
open R5TRSplit (count owner leftEnd rightEnd piece readCol parentAt)
open R5TRTerminal (Body Children selected)
open R5TRAssembly (Start)

abbrev Low (M : Model) (D : M.N → M.N → M.N → M.R) :=
  ∀ {X : Type} {Γ : Ctx M X} {s a i : X → M.N}, Local.Num Γ s → Local.Num Γ a →
    Local.Num Γ i → Real Γ (fun j => D (s j) (a j) (i j))

variable (D : M.N → M.N → M.N → M.R) (d : Low M D)

def field (s a i : M.N) := if i < len R (f.p.stateAt s) a then embed G (D s a i) else stop G

def Row (s a : M.N) (u : M.R) := ∀ i, G.col u i = field f D s a i

def Shows (x u : M.R) := ∃ s a, x = record G s a ∧ Row f D s a u

include d in
theorem fieldLow {s a i : X → M.N} (u : Local.Num Γ s) (v : Local.Num Γ a) (w : Local.Num Γ i) :
    Real Γ (fun j => field f D (s j) (a j) (i j)) := by
  have h := w.lt (R5TRClosedKeys.countLow f u v)
  simp only [R.less] at h
  exact R5TRReadback.branch h ((Real.const _).pair G (d u v w)) (Real.const _)

include d in
theorem showsLow : Binary (M:=M) (Shows f D) := by
  intro _ _ _ _ x u
  refine exN ?_
  intro _ _ _ p _ s
  refine exN ?_
  intro _ _ _ r _ a
  let z := p.trans r
  refine ((real (z.real x)).eq (motherLow G (num (r.num s)) (num a) (Real.const _))).and (allN ?_)
  intro _ _ _ t _ i
  exact (G.col_def (real ((z.trans t).real u)) (num i)).eq
    (fieldLow f D d (num ((r.trans t).num s)) (num (t.num a)) (num i))

def rows := (binary_family G (showsLow f D d)).choose

theorem rowAt (s a : M.N) (u : M.R) : G.edge (rows f D d) (record G s a) u ↔ Row f D s a u := by
  refine ((binary_family G (showsLow f D d)).choose_spec _ _).trans ⟨?_,fun p => ⟨s,a,rfl,p⟩⟩
  rintro ⟨_,_,e,w⟩
  obtain ⟨rfl,rfl,_⟩ := motherInj e
  exact w

theorem total (s a : M.N) : ∃! u, G.edge (rows f D d) (record G s a) u := by
  obtain ⟨u,e⟩ := G.of_bits (P:=fun i j => M.lower j (field f D s a i))
    (fun i j => (num j).mem (fieldLow f D d (Local.Num.const _) (Local.Num.const _) (num i)))
  have h : Row f D s a u := fun i => M.real_ext (e i)
  refine ⟨u,(rowAt f D d s a u).mpr h,fun v p => ?_⟩
  by_contra ne
  obtain ⟨i,_,w⟩ := Words.first G ne
  exact w (((rowAt f D d s a v).mp p i).trans (h i).symm)

abbrev letters (s a i : M.N) := G.numeral (R5TRClosedKeys.digit R (f.p.stateAt s) a i)

theorem lettersLow : Low M (letters f) := fun u v w => (R5TRClosedKeys.digitLow f u v w).numeral G

abbrev digits := rows f (letters f) (lettersLow f)

theorem digitsTotal (s a : M.N) : ∃! u, G.edge (digits f) (record G s a) u :=
  total f _ (lettersLow f) s a

theorem digitsAt (s a : M.N) (u : M.R) : G.edge (digits f) (record G s a) u ↔
    ∀ i, G.col u i = if i < len R (f.p.stateAt s) a then
      embed G (G.numeral (R5TRClosedKeys.digit R (f.p.stateAt s) a i)) else stop G :=
  rowAt f _ (lettersLow f) s a u

variable {f} {facts : Facts M} (A : Start f facts) {s a i : M.N} {u : M.R}

/-- Every non-padding column has a physical child. Read its actual address,
    slice and either the old closed source or a name in the first pool. -/
theorem origin (h : Closed f s a) (w : G.edge (digits f) (record G s a) u)
    {y : M.R} (e : G.col u i = embed G y) :
    let x := f.p.stateAt s
    let H := trunk R x a
    let b := R5TRClosedKeys.child R x a i
    let c := R5TRSplit.body R a H i
    i < len R x a ∧ y = letters f s a i ∧
    trunk R x b = part R H (R.S (offset R x a i)) (offset R x a (R.S i)) ∧
    program pr_column R (R.pair x b) = R.S c ∧
    (Closed f s b ∨ Step f s a b ∧ ∃ d,
      (firstPool A).has (name G s b (R5TRPropagate.limit R c) d)) := by
  rw [(digitsAt f s a u).mp w i] at e
  split at e
  · rename_i l
    obtain ⟨t,c,_,_,z⟩ := R5TRClosed.direct A h l
    refine ⟨l,(G.pair_eq e).2.symm,t,c,?_⟩
    rcases z with k|⟨v,r,_,p,_⟩
    · exact .inl (R5TRClosed.closedAt.mp k.1)
    exact .inr ⟨v,r,p⟩
  exact (R5TRSplit.apart G _ _ e).elim
end
end R5TRClosedList
