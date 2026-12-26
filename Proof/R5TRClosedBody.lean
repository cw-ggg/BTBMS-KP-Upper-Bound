import R5TRClosedSlice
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
open R5TRAssembly (Start Page)
open R5TRFibres (Static axis)
open R5TRPropagate (Window event limit Table)
open R5TRBooks (col pos Tag domain domainAt memHead writtenTag unique)
variable {f} {facts : Facts M} (A : Start f facts) {x y u v : M.R} {s a b c : M.N}
local notation "freeName" => free G (G.numeral G.zero)
local notation "initial" => event G G.zero false
open R5TRSplit (owner root body)

abbrev record (G : Ground M) (s a : M.N) := mother G s a (G.numeral G.zero)

theorem closedAt : (pool f).has (record G s a) ↔ Closed f s a := by
  constructor
  · rintro ⟨_,_,_,e,g⟩
    obtain ⟨rfl,rfl,_⟩ := motherInj e
    exact ⟨_,g⟩
  rintro ⟨_,h⟩; exact ⟨_,_,_,rfl,h⟩

theorem chosenClosed : ∃! q, Chosen G A.W.signs (pool f) q :=
  chooseBad G _ _ A.W.well (R5TRTerminal.closedLow f _) (fun _ _ => rfl) (badClosed f facts A.w)

/-- The same closed root code works both for the empty outer column and
for a closed child with one naked slot. Only the latter needs an old source. -/
theorem direct (cl : Closed f s a) {i : M.N}
    (rank : i < total R (owner R a) (trunk R (f.p.stateAt s) a)) :
    let H := trunk R (f.p.stateAt s) a
    let b := physicalAddr R a (root R a H i)
    let c := body R a H i
    trunk R (f.p.stateAt s) b = part R H (R.S (root R a H i)) (root R a H (R.S i)) ∧
    program pr_column R (R.pair (f.p.stateAt s) b) = R.S c ∧
    f.At s b R.zero (owner R a) (R5TRSplit.top R c) ∧
    program pr_resolve R (R.pair b (program pr_number R a)) = R.S a ∧
    (((pool f).has (record G s b) ∧ program pr_count R c = R.S R.zero ∧ R5TRSplit.top R c = R.zero ∧
      ∀ j d, ¬ (firstPool A).has (name G s b j d)) ∨
    (Step f s a b ∧ ∃ d, let y := name G s b (R5TRPropagate.limit R c) d
      G.edge A.F freeName (mother G s b d) ∧ (firstPool A).has y ∧ col f y = c ∧
      pos f initial y = program pr_skip R c ∧ ∀ j v,
        R5TRLastWord.Reads f A.D (Table.key (G:=G) y j) v ↔
          A.D.Whole R (mother G s b d) b (R5TRLastWord.cutRoot R c j (trunk R (f.p.stateAt s) b)) v)) := by
  have h := (R5TRSplit.laws R facts _ _ _ i).1 rank
  obtain ⟨read,r⟩ := physicalRead facts _ _ _ h.1
  obtain ⟨d,hc,_⟩ := id cl
  have e := (shape facts (f.p.valid s) a d i hc).2 rank
  refine ⟨e,read,(slot_of_column R facts read _).trans (R5TRSplit.head R facts h.2.1).1,r,?_⟩
  rcases dichotomy facts cl read h.2.1 r with ⟨z,len,e⟩|step
  · have k : Closed f s (physicalAddr R a (root R a (trunk R (f.p.stateAt s) a) i)) := ⟨_,read,z⟩
    exact .inl ⟨closedAt.mpr k,len,e,noFirst A k⟩
  exact .inr ⟨step,issue A cl step read⟩
end
end R5TRClosed
