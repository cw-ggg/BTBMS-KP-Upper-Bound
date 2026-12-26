import R5TRClosedBody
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
section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (B : RawModel P)

abbrev norm (d H : N) := program pr_norm B (B.pair d H)
abbrev child (x a i : N) := R5TRClosed.subAddr B a (trunk B x a) i
abbrev digit (x a i : N) := norm B (program pr_number B (child B x a i)) (piece B a (trunk B x a) i)
abbrev orig (x a i : N) := norm B (program pr_number B a) (piece B a (trunk B x a) i)
end

theorem trunkLow {s a : X → M.N} (u : Local.Num Γ s) (v : Local.Num Γ a) :
    Local.Num Γ (fun j => trunk R (f.p.stateAt (s j)) (a j)) := by
  have z := appLow (R:=R) (program_pr R5TRLastWord.pr_level) ((f.stateLow u).pair G v)
  have l := appLow (R:=R) Raw.PR.id.right v
  have p := appLow (R:=R) (program_pr R5TRSplit.pr_lead) (appLow (R:=R) (program_pr pr_source) (z.pair G l))
  have r := appLow (R:=R) (program_pr R5TRLastWord.pr_boundary) (z.pair G (l.pair G p))
  unfold R5TRLastWord.trunk part R5TRLastWord.untilAt R5TRSplit.parentAt R5TRSplit.readCol R5TRLastWord.levelAt
  rw [←f.p.pack,←f.p.succ]
  exact appLow (R:=R) (program_pr R5TRSplit.pr_portion) (z.pair G ((l.next G).pair G r))

theorem countLow {s a : X → M.N} (u : Local.Num Γ s) (v : Local.Num Γ a) :
    Local.Num Γ (fun j => count R (a j) (trunk R (f.p.stateAt (s j)) (a j))) := by
  unfold count total owner
  rw [←f.p.pack,←f.p.succ]
  exact appLow (R:=R) (program_pr R5TRSplit.pr_total)
    (((appLow (R:=R) (program_pr pr_number) v).next G).pair G (trunkLow f u v))

theorem childLow {s a i : X → M.N} (u : Local.Num Γ s) (v : Local.Num Γ a) (t : Local.Num Γ i) :
    Local.Num Γ (fun j => child R (f.p.stateAt (s j)) (a j) (i j)) := by
  have l := appLow (R:=R) (program_pr R5TRSplit.pr_place)
    ((((appLow (R:=R) (program_pr pr_number) v).next G).pair G (trunkLow f u v)).pair G t)
  unfold child R5TRClosed.subAddr add startAt owner
  rw [←f.p.pack,←f.p.succ]
  exact (appLow (R:=R) Raw.PR.id.left v).pair G (appLow (R:=R) (program_pr pr_add)
    (((appLow (R:=R) Raw.PR.id.right v).next G).pair G l))

theorem digitLow {s a i : X → M.N} (u : Local.Num Γ s) (v : Local.Num Γ a) (t : Local.Num Γ i) :
    Local.Num Γ (fun j => digit R (f.p.stateAt (s j)) (a j) (i j)) := by
  have p := appLow (R:=R) (program_pr pr_number) (childLow f u v t)
  have h := trunkLow f u v
  have o := ((appLow (R:=R) (program_pr pr_number) v).next G).pair G h
  have l := appLow (R:=R) (program_pr R5TRSplit.pr_place) (o.pair G t)
  have r := appLow (R:=R) (program_pr R5TRSplit.pr_place) (o.pair G (t.next G))
  unfold digit norm piece part R5TRSplit.rightEnd R5TRSplit.leftEnd startAt owner
  rw [←f.p.pack,←f.p.succ]
  exact appLow (R:=R) (program_pr pr_norm) (p.pair G
    (appLow (R:=R) (program_pr R5TRSplit.pr_portion) (h.pair G (l.pair G r))))
end
end R5TRClosedKeys
