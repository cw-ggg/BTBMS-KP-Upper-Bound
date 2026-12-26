import R5TRAlignment

/-! A nonvacuous pair test on the already constructed clocks. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TRTerminal
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment
open R5WCode Encodable Denumerable
open TBMS.Native (Entry Column)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section

open Fusion
variable {M : Model} {G : Ground M} {A D : Axis M} {P : Pools G}

/-- Only pairs that actually occur in an earlier choice need to be tested. -/
def actualPairs (A D : Axis M) (P : Pools G) :=
  ∀ s, D.has s → ∀ i x y, (∃ j, D.has j ∧ D.lt j s ∧
    ∀ k, D.has k → (j=k ∨ D.lt j k) → D.lt k s → ∃ u, pick A P k u ∧
      G.col u i = x ∧ G.col u (G.succ i) = y) → (P.row s).has x ∧ (P.row s).lt y x

theorem pairs (a : Paid A) (d : Paid D) (sub : Support A D P) (test : actualPairs A D P)
    (first : ∀ s, D.has s → (¬∃ j, D.has j ∧ D.lt j s) → P.bad s) :
    Pairs A D P := by
  have existsPick : ∀ s, D.has s → ∃ u, pick A P s u := by
    have low : Unary (M:=M) (fun s => ∃ u, pick A P s u) :=
      fun t => exR fun _ r _ v => pickLow A P a (r.real t) v
    refine d.wf.simple G.low (low (realId M)) ?_
    intro s hs ih
    let Q := filter D (fun t => t=s ∨ D.lt t s)
    have paid : Paid Q := d.filter G (fun t => (Simple.eqR t (Term.const s)).or
      (d.low.lt t (Term.const s)))
    have lt {t k} (b : Q.has t) (r : D.has k) (l : D.lt k t) : D.lt k s := by
      rcases b.2 with rfl|h
      · exact l
      exact d.order.trans _ _ _ r b.1 hs l h
    have keep : Pairs A Q P := by
      rintro t b i x y ⟨j,h,l,e⟩
      refine test _ b.1 i x y ⟨_,h.1,l,?_⟩
      intro k r f v
      have ks := lt b r v
      obtain ⟨u,p⟩ := ih _ r ks
      exact ⟨u,p,e _ ⟨r,.inr ks⟩ f v _ p⟩
    have base (t) (h : Q.has t) (z : ¬∃ j, Q.has j ∧ Q.lt j t) : P.bad t := by
      refine first _ h.1 ?_
      rintro ⟨j,r,l⟩
      exact z ⟨j,⟨r,.inr (lt h r l)⟩,l⟩
    obtain ⟨u,p,_⟩ := propagate _ _ _ a paid (fun _ h => sub _ h.1) keep base s ⟨hs,.inl rfl⟩
    exact ⟨u,p⟩
  rintro s b i x y ⟨j,h,l,e⟩
  refine test _ b i x y ⟨j,h,l,?_⟩
  intro k r f v
  obtain ⟨u,p⟩ := existsPick k r
  exact ⟨u,p,e _ r f v _ p⟩

end
end R5TRTerminal
