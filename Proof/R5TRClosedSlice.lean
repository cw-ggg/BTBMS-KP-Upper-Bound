import R5TRClosedRange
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
open R5TRSplit (owner parentAt Inside)

section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (B : RawModel P)

abbrev subAddr (a H i : N) := B.pair (B.left a) (add B (B.S (B.right a)) (startAt B (owner B a) H i))

def Shape (x a c i : N) := program pr_column B (B.pair x a) = B.S c →
    let H := trunk B x a
    (i < R5TRSplit.width B H → parentAt B H B.zero = owner B a ∧ ¬parentAt B H i < owner B a) ∧
    (i < total B (owner B a) H → trunk B x (subAddr B a H i) =
      part B H (B.S (startAt B (owner B a) H i)) (startAt B (owner B a) H (B.S i)))
end

theorem trunkStd (x : Expr) (a : Addr) :
    trunk U (encode x) (encode a) = encode (Range.trunk x a) := by
  unfold R5TRLastWord.trunk R5TRLastWord.levelAt part R5TRLastWord.untilAt parentAt R5TRSplit.readCol
  rw [show U.right (encode a) = a.2 from U.right_pair _ _]
  action_std
  rfl

theorem subStd (x : Expr) (a : Addr) (i : ℕ) :
    subAddr U (encode a) (encode (Range.trunk x a)) i = encode (Range.child x a i) := by
  unfold subAddr add startAt owner
  rw [show U.right (encode a) = a.2 from U.right_pair _ _,show U.left (encode a) = encode a.1 from U.left_pair _ _]
  action_std
  rfl

theorem shapeStd {E : BTBMS.Forest} (v : BTBMS.Scan.InL E) (a c i : ℕ) :
    Shape U (encode (enc E)) a c i := by
  rw [←encode_ofNat (α:=Addr) a]
  unfold Shape
  dsimp only
  rw [trunkStd,subStd,trunkStd]
  unfold total R5TRSplit.width parentAt R5TRSplit.readCol owner part startAt
  action_std
  rw [some_iff]
  intro e
  simp only [encode_injective.eq_iff]
  exact Range.rangeStd v (by rw [e]; rfl) _

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {x a c i : M.N}

theorem shape (facts : Facts M) (v : Valid R x) (a c i : M.N) : Shape R x a c i := by
  obtain ⟨j,u,rfl⟩ := v
  have t := transfer facts R (P:=fun {_} [_] [_] {P} B z =>
    P weakIndex (B.left z) (B.left z) → Shape B (program state_pr B (B.left z))
      (B.left (B.right z)) (B.left (B.right (B.right z))) (B.right (B.right (B.right z)))) (by
      refine (Raw.PR.id.left.rel Raw.PR.id.left weak_test.1).imp ?_
      unfold Shape; dsimp only; track_pr) (by
      intro z
      simp only [weakIndex,weak_test.exact]
      rintro ⟨E,_,g,_,_⟩
      rw [program_std,ofNat_nat,encode_nat,readState g]
      exact shapeStd (BTBMS.Closure.std_inL ((R4Forest.Histories.represented _).mpr ⟨_,g⟩)) _ _ _)
    (R.pair j (R.pair a (R.pair c i)))
  simp only [R.left_pair,R.right_pair] at t
  exact t u

/-- Adapted from R5TRSplit.cover. The physical input here is the post-root
body in the same forest, without a host-slot or a presentation. -/
theorem partition (facts : Facts M) (v : Valid R x)
    (read : program pr_column R (R.pair x a) = R.S c) {u : M.N}
    (l : u < R5TRSplit.width R (trunk R x a)) : ∃! i, Inside R (owner R a) (trunk R x a) i u := by
  have e := ((shape facts v a c u read).1 l).1
  generalize trunk R x a = H at e l ⊢
  generalize owner R a = r at e ⊢
  have tr := transferEx facts R (P:=fun B z =>
      let t := B.left z
      let b := B.left t
      let c := B.left (B.right t)
      let d := B.right (B.right t)
      d < R5TRSplit.width B c → parentAt B c B.zero = b → Inside B b c (B.right z) d)
    (by dsimp only; unfold Inside; track_pr) (by
      intro z
      simp only [Inside,R5TRSplit.width,parentAt,R5TRSplit.readCol,startAt,total]
      action_std
      simp only [lPair,rPair]
      by_cases t : U.right (U.right z) < (ofNat Expr (U.left (U.right z))).columns.length ∧
        R5TRSplit.lead (R5TRSplit.source (ofNat Expr (U.left (U.right z))) 0) = U.left z
      · obtain ⟨i,b⟩ := R5TRSplit.locate t.1 t.2
        exact ⟨i,fun _ _ => b⟩
      exact ⟨0,fun f g => (t ⟨f,g⟩).elim⟩) (R.pair r (R.pair H u))
  obtain ⟨i,t⟩ := tr
  simp only [R.left_pair,R.right_pair] at t
  have b := t l e
  have no {i j} (f : Inside R r H i u) (g : Inside R r H j u) (ij : i < j) : False := by
    have z : R.S i ≤ j := by rw [R.s]; exact (R.M.next _ _).mpr ij
    rcases z.eq_or_lt with rfl|w
    · exact g.2.1 f.2.2
    exact g.2.1 (f.2.2.trans (((R5TRSplit.laws R facts r H _ _).1 (w.trans g.1)).2.2 w))
  exact ⟨i,b,fun _ c => le_antisymm (not_lt.mp (no b c)) (not_lt.mp (no c b))⟩

end
end R5TRClosed
