import R5TRClosedTransfer
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosed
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
open R5TRTerminal (forests closed Body Children)
open R5TRReadback (Letters)

theorem keyLow {s a : X → M.N} (u : Local.Num Γ s) (v : Local.Num Γ a) :
    Local.Num Γ (fun j => key R (f.p.stateAt (s j)) (a j)) := by
  have z := appLow (R:=R) (program_pr R5TRLastWord.pr_level) ((f.stateLow u).pair G v)
  have l := appLow (R:=R) Raw.PR.id.right v
  have p := appLow (R:=R) (program_pr R5TRSplit.pr_lead) (appLow (R:=R) (program_pr pr_source) (z.pair G l))
  have r := appLow (R:=R) (program_pr R5TRLastWord.pr_boundary) (z.pair G (l.pair G p))
  have b := appLow (R:=R) (program_pr R5TRSplit.pr_portion) (z.pair G ((l.next G).pair G r))
  have t := appLow (R:=R) (program_pr pr_norm) ((appLow (R:=R) (program_pr pr_number) v).pair G b)
  unfold key R5TRLastWord.trunk part R5TRLastWord.untilAt R5TRSplit.parentAt R5TRSplit.readCol R5TRLastWord.levelAt
  rw [←f.p.pack,←f.p.succ]; exact t

def Shows (x u : M.R) := ∃ s a, Closed f s a ∧ x = G.numeral (key R (f.p.stateAt s) a) ∧
    u = mother G s a (G.numeral G.zero)

theorem showsLow : Binary (M:=M) (Shows f) := by
  intro _ _ _ _ x u
  refine exN ?_
  intro _ _ _ r _ i
  refine exN ?_
  intro _ _ _ t _ a
  let s := num (t.num i)
  let p := r.trans t
  exact (closedLow f s (num a)).and (((real (p.real x)).eq ((keyLow f s (num a)).numeral G)).and
    ((real (p.real u)).eq (motherLow G s (num a) (Real.const _))))

def graph := (binary_family G (showsLow f)).choose

theorem graphAt (x u : M.R) : G.edge (graph f) x u ↔ Shows f x u :=
  (binary_family G (showsLow f)).choose_spec _ _

def Rlt (u v : M.R) := ∃ x y, G.edge (graph f) x u ∧ G.edge (graph f) y v ∧ G.edge (nativeCmp f) x y

theorem rltLow : Binary (M:=M) (Rlt f) := by
  intro _ _ _ _ u v
  refine exR ?_
  intro _ _ _ r _ x
  refine exR ?_
  intro _ _ _ t _ y
  let p := r.trans t
  exact (G.edge_def (Term.const _) (t.real x) (p.real u)).and
    ((G.edge_def (Term.const _) y (p.real v)).and (G.edge_def (Term.const _) (t.real x) y))

def closedCmp := (binary_family G (rltLow f)).choose
abbrev pool := closed f (closedCmp f)

theorem compareAt {s t a b : M.N} (h : Closed f s a) (k : Closed f t b) :
    (pool f).lt (mother G s a (G.numeral G.zero)) (mother G t b (G.numeral G.zero)) ↔
      Before R (key R (f.p.stateAt s) a) (key R (f.p.stateAt t) b) := by
  refine ((binary_family G (rltLow f)).choose_spec _ _).trans ?_
  constructor
  · rintro ⟨x,y,w,z,l⟩
    obtain ⟨_,_,_,rfl,u⟩ := (graphAt f _ _).mp w
    obtain ⟨_,_,_,rfl,v⟩ := (graphAt f _ _).mp z
    obtain ⟨rfl,rfl,_⟩ := motherInj u
    obtain ⟨rfl,rfl,_⟩ := motherInj v
    exact (nativeAt f _ _).mp l
  exact fun l => ⟨_,_,(graphAt f _ _).mpr ⟨_,_,h,rfl,rfl⟩,(graphAt f _ _).mpr ⟨_,_,k,rfl,rfl⟩,
    (nativeAt f _ _).mpr l⟩

def alphabet : Axis M := ⟨fun x => ∃ u, G.edge (graph f) x u,G.edge (nativeCmp f)⟩

theorem numeral {x : M.R} (h : (alphabet f).has x) : ∃ z, x = G.numeral z := by
  obtain ⟨_,g⟩ := h
  obtain ⟨_,_,_,e,_⟩ := (graphAt f _ _).mp g
  exact ⟨_,e⟩

theorem linear (facts : Facts M) : Linear M (alphabet f).has (alphabet f).lt := by
  constructor
  · intro x h
    obtain ⟨a,rfl⟩ := numeral f h
    exact fun e => (laws R facts a a a).1 ((nativeAt f _ _).mp e)
  · intro x y z u v w
    obtain ⟨a,rfl⟩ := numeral f u
    obtain ⟨b,rfl⟩ := numeral f v
    obtain ⟨c,rfl⟩ := numeral f w
    exact fun l t => (nativeAt f _ _).mpr ((laws R facts a b c).2.1
      ((nativeAt f _ _).mp l) ((nativeAt f _ _).mp t))
  intro x y u v
  obtain ⟨a,rfl⟩ := numeral f u
  obtain ⟨b,rfl⟩ := numeral f v
  rcases (laws R facts a b b).2.2 with l|l|l
  · exact .inl ((nativeAt f _ _).mpr l)
  · exact .inr (.inl (congrArg G.numeral l))
  exact .inr (.inr ((nativeAt f _ _).mpr l))

theorem defined : (alphabet f).Defined := ⟨fun x => exR fun _ r _ u =>
  G.edge_def (Term.const _) (r.real x) u,fun x y => G.edge_def (Term.const _) x y⟩

local notation "Z" => G.numeral G.zero

def Tagged (x v : M.R) := ∃ u, G.edge (graph f) x u ∧ G.pair Z u = v

theorem tagLow : Binary (M:=M) (Tagged f) := fun x v => exR fun _ r _ u =>
  (G.edge_def (Term.const _) (r.real x) u).and (G.pair_def (Term.const _) u (r.real v))

def letters (facts : Facts M) : Letters G where
  alphabet := alphabet f
  defined := defined f
  linear := linear f facts
  classes := point G
  paid := pointPaid G
  records := (binary_family G (tagLow f)).choose
  cover := fun _ ⟨u,h⟩ => ⟨_,u,rfl,((binary_family G (tagLow f)).choose_spec _ _).mpr ⟨_,h,rfl⟩⟩
  monotone := by
    intro _ _ _ _ _ _ _ _ x y _
    obtain ⟨_,_,a⟩ := ((binary_family G (tagLow f)).choose_spec _ _).mp x
    obtain ⟨_,_,b⟩ := ((binary_family G (tagLow f)).choose_spec _ _).mp y
    exact .inr ((G.pair_eq a).1.symm.trans (G.pair_eq b).1)

omit [LinearOrder M.N] [Zero M.N] in
theorem partsLow (G : Ground M) : Binary (M:=M) (fun b _ => (point G).has b) :=
  fun b _ => Simple.eqR b (Term.const _)

def children (facts : Facts M) : Children G (pool f) where
  letters := alphabet f
  defined := defined f
  linear := linear f facts
  groups := point G
  paid := pointPaid G
  parts := (binary_family G (E:=fun b _ => (point G).has b) (partsLow G)).choose
  cover := fun _ _ => ⟨Z,rfl,((binary_family G (E:=fun b _ => (point G).has b) (partsLow G)).choose_spec _ _).mpr rfl⟩
  priority := fun _ _ _ _ b c _ _ _ _ _ => .inr (Eq.trans b (Eq.symm c))
  source := by
    intro b _
    refine .inl ⟨graph f,?_,?_⟩
    · rintro x ⟨⟨u,g⟩,_⟩
      obtain ⟨s,a,⟨c,h,k⟩,_,e⟩ := (graphAt f _ _).mp g
      exact ⟨u,⟨s,a,c,e,h,k⟩,g⟩
    exact fun _ _ _ _ _ _ l _ _ g d => ((binary_family G (rltLow f)).choose_spec _ _).mpr ⟨_,_,g,d,l⟩
end
end R5TRClosed
