import R5TRClosedKeysIssue
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedKeys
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
open R5TRClosed (pr_norm physicalAddr record firstPool pool)
open R5TRSplit (owner root body piece count raw)
open R5TRClosedList (Live)
open R5TRReadback (Frozen)
open R5TRAssembly (Start)
open R5TRBooks (col)
open R5TRFibres (Static axis)
open R5TRPropagate (limit Table)
open R5TRTerminal (good Read Children)
open R5TRClosed (shortChosen)
variable {f} {s a i b j t k : M.N} {q p x y : M.R} {facts : Facts M} (A : Start f facts)
local notation "freeName" => free G (G.numeral G.zero)

variable (f)

theorem colLow {s a i : X → M.N} (u : Local.Num Γ s) (v : Local.Num Γ a) (t : Local.Num Γ i) :
    Local.Num Γ (fun j => headCol f (s j) (a j) (i j)) := by
  have h := trunkLow f u v
  have o := ((appLow (R:=R) (program_pr pr_number) v).next G).pair G h
  have l := appLow (R:=R) (program_pr R5TRSplit.pr_place) (o.pair G t)
  unfold headCol R5TRSplit.body R5TRSplit.readCol R5TRSplit.root startAt owner
  rw [←f.p.pack,←f.p.succ]
  exact appLow (R:=R) (program_pr pr_source) (h.pair G l)

variable {f}

theorem aliasLow {s a i : X → M.N} {y : X → M.R} (u : Local.Num Γ s) (v : Local.Num Γ a)
    (t : Local.Num Γ i) (r : Real Γ y) :
    Simple Γ (fun j => Alias A (s j) (a j) (i j) (y j)) := by
  have b := childLow f u v t
  have l := appLow (R:=R) (program_pr R5TRPropagate.pr_zeros) (colLow f u v t)
  have o := (appLow (R:=R) (program_pr pr_number) v).next G
  unfold Alias owner
  rw [←f.p.succ]
  refine exR ?_
  intro _ _ _ p _ d
  exact ((r.comp p).eq (nameLow (u.comp p) (b.comp p) (l.comp p) (real d))).and
    ((G.col_def (A.D.dataLow (motherLow G (u.comp p) (b.comp p) (real d))) (o.comp p)).eq (Real.const _))

variable (f q)
def Rep (b x : M.R) (s a i : M.N) := Live f q s a i ∧ b = G.numeral (groupAt f s a i) ∧ x = code f s a i

theorem repLow {s a i : X → M.N} {b x : X → M.R} (z : Real Γ b) (e : Real Γ x)
    (u : Local.Num Γ s) (v : Local.Num Γ a) (t : Local.Num Γ i) :
    Simple Γ (fun j => Rep f q (b j) (x j) (s j) (a j) (i j)) := by
  have g := appLow (R:=R) (program_pr pr_group) (colLow f u v t)
  exact (liveLow f q u v t).and ((z.eq (g.numeral G)).and (e.eq ((digitLow f u v t).numeral G)))

def Part (b x : M.R) := ∃ s a i, Rep f q b x s a i

theorem partLow : Binary (M:=M) (Part f q) := by
  intro _ _ _ _ b x
  refine exN ?_
  intro _ _ _ u _ s
  refine exN ?_
  intro _ _ _ v _ a
  refine exN ?_
  intro _ _ _ r _ i
  let t := u.trans (v.trans r)
  exact repLow f q (real (t.real b)) (real (t.real x)) (num ((v.trans r).num s)) (num (r.num a)) (num i)

def parts := (binary_family G (partLow f q)).choose

theorem partAt (b x : M.R) : G.edge (parts f q) b x ↔ Part f q b x :=
  (binary_family G (partLow f q)).choose_spec _ _

variable {f}
def Target (b x y : M.R) := ∃ s a i, Rep f q b x s a i ∧
  ((b = G.numeral R.zero ∧ y = record G s (addr f s a i)) ∨
   (b ≠ G.numeral R.zero ∧ Alias A s a i y))

theorem targetLow (b : M.R) : Binary (M:=M) (Target q A b) := by
  intro _ _ _ _ x y
  refine exN ?_
  intro _ _ _ u _ s
  refine exN ?_
  intro _ _ _ v _ a
  refine exN ?_
  intro _ _ _ r _ i
  let t := u.trans (v.trans r)
  let S := num ((v.trans r).num s)
  let B := num (r.num a)
  let Y := real (t.real y)
  exact (repLow f q (Real.const _) (real (t.real x)) S B (num i)).and
    (((Simple.eqR (Term.const _) (Term.const _)).and (Y.eq (motherLow G S
      (childLow f S B (num i)) (Real.const _)))).or
      ((Simple.eqR (Term.const _) (Term.const _)).neg.and (aliasLow A S B (num i) Y)))

def graph (b : M.R) := (binary_family G (targetLow q A b)).choose

theorem graphAt (b x y : M.R) : G.edge (graph q A b) x y ↔ Target q A b x y :=
  (binary_family G (targetLow q A b)).choose_spec _ _
end
end R5TRClosedKeys
