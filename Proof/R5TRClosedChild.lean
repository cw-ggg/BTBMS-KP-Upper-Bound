import R5TRClosedChildTransfer
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedChild
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRAlignment.Frame R5TRRegistration R5TRClock R5TRClosed
open R5TRSplit (total owner root body)
open R5TRLastWord (trunk)
open R5TRAssembly (Start)
open R5TRTerminal (selected good)
open R5TRPropagate (Window)
noncomputable section
variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
  {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G} {f : Frame path R}
  {facts : Facts M} {s a i j : M.N} {W : Window G} {q : M.R}

theorem old (facts : Facts M) (h : Chosen G (short f W) (pool f) q)
    (sel : G.col q j = record G s a) (cl : Closed f s a)
    (rank : i < total R (owner R a) (trunk R (f.p.stateAt s) a)) :
    let H := trunk R (f.p.stateAt s) a
    let b := physicalAddr R a (root R a H i)
    Closed f s b → GoodAt G (pool f) (record G s b) := by
  intro H b c
  refine oldWeak (facts:=facts) h sel cl rank c ?_
  intro rev
  exact (laws R facts _ R.zero R.zero).1 ((laws R facts _ _ _).2.1 rev (strict facts cl rank c))

variable (A : Start f facts)

theorem selectedOld
    (sel : (selected G (pool f) (shortChosen A).choose).has (record G s a))
    (rank : i < total R (owner R a) (trunk R (f.p.stateAt s) a)) :
    let H := trunk R (f.p.stateAt s) a
    let b := physicalAddr R a (root R a H i)
    Closed f s b → (good G (pool f)).has (record G s b) := by
  obtain ⟨mem,j,e⟩ := sel
  exact old facts (shortChosen A).choose_spec.1 e (closedAt.mp mem) rank

/-- Both destinations are the original ones. In the old branch the very
same physical child is good and is absent from every first-pool alias. -/
theorem sources
    (sel : (selected G (pool f) (shortChosen A).choose).has (record G s a))
    (rank : i < total R (owner R a) (trunk R (f.p.stateAt s) a)) :
    let H := trunk R (f.p.stateAt s) a
    let b := physicalAddr R a (root R a H i)
    let c := body R a H i
    ((good G (pool f)).has (record G s b) ∧ (pool f).lt (record G s b) (record G s a) ∧
      program pr_count R c = R.S R.zero ∧ R5TRSplit.top R c = R.zero ∧
      ∀ j d, ¬(firstPool A).has (name G s b j d)) ∨
    (Step f s a b ∧ ∃ d, let y := name G s b (R5TRPropagate.limit R c) d
      G.edge A.F (free G (G.numeral G.zero)) (mother G s b d) ∧ (firstPool A).has y ∧
      R5TRBooks.col f y = c ∧ R5TRBooks.pos f (R5TRPropagate.event G G.zero false) y = program pr_skip R c ∧
      ∀ j v, R5TRLastWord.Reads f A.D (R5TRPropagate.Table.key (G:=G) y j) v ↔
        A.D.Whole R (mother G s b d) b (R5TRLastWord.cutRoot R c j (trunk R (f.p.stateAt s) b)) v) := by
  have cl := closedAt.mp sel.1
  rcases (direct A cl rank).2.2.2.2 with ⟨mem,t⟩|new
  · have z := closedAt.mp mem
    exact .inl ⟨selectedOld A sel rank z,comparison facts cl rank z,t⟩
  exact .inr new

end
end R5TRClosedChild
