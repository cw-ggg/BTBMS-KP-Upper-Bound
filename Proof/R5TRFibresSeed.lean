import R5TRFibres
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRFibres
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)
open OmegaY.PTO.Sentence (num)
open Encodable
open R4Validity (enc)
open BTBMS.Closure (spxSeedH)
variable {n : ℕ} {path : R5TRClock.Path ((n+1)+2) G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) (facts : Facts M)

/-- In every chart on this axis, repeat the same genuine complete offer.
It has a unique late token. The issued static alias occurs in the first
pool and at the lower entrance, but cannot occur at the source grade. -/
theorem seed (c : Chart G (axis W) (Update f) F) (cmp : M.F) :
    let A := T f (frozen W f facts) (axisPaid W) F (n+1)
    ∃ q tok t, (∀ i, A.Offer (G.col q i)) ∧ ¬ Presentation A q ∧
      G.edge (tokens W F) q tok ∧ G.edge F (stamp G (G.pair q tok)) (G.col t G.zero) ∧
      ((bottom W F f cmp).row q).has t ∧
      ((fullTarget f (axisPaid W) F (grade G n) cmp).row (G.pair q tok)).has t ∧
      ∀ y, ¬ ((fullTarget f (axisPaid W) F (grade G (n+1)) cmp).row (G.pair q tok)).has y := by
  let s := G.zero
  let u := num R.toRaw (encode outer)
  let v := num R.toRaw (encode inner)
  let H := num R.toRaw (encode (enc (spxSeedH 0 ((n+1)+1))))
  let J := num R.toRaw (encode (enc (spxSeedH 1 (n+1))))
  let first := free G (G.numeral G.zero)
  have z : (axis W).has first := .inl ⟨_,rfl,rfl⟩
  obtain ⟨base,e,h⟩ := initialSteps f facts
  obtain ⟨U,A,p,eq⟩ := beginLog f base
  have zero : (0 : M.N) = G.zero := R.z.symm.trans f.p.zero.symm
  rw [←eq] at e
  obtain ⟨E,B,_,_,_,_,b⟩ := addChild facts c z p e (.inl ⟨_,rfl⟩) (.inl ⟨zero,_,rfl⟩)
  let d := data G (R.M.S 0) E B
  let D := frozen W f facts
  obtain ⟨src,gradeH,inside,dst,gradeJ,pt⟩ := f.seed facts
  obtain ⟨x,atx⟩ := D.allSlots f (n+1) (written G (axisPaid W) F) (d:=d)
    ((written_iff G _ _ _).mpr ⟨first,z,b⟩) src gradeH
  let offer := G.pair x (name G s u s d)
  obtain ⟨q,cols⟩ := G.of_bits (P:=fun _ j => M.lower j offer)
    (fun _ j => Simple.mem j (Term.const _))
  have slot (i) : G.col q i = offer := M.real_ext (cols i)
  have all (i) : (T f D (axisPaid W) F (n+1)).Offer (G.col q i) := ⟨_,_,_,atx,slot i⟩
  obtain ⟨tok,t,_⟩ := grant W F all
  have link := (step_iff f facts _ _ _).mp h
  obtain ⟨r,_,col,_⟩ := h
  obtain ⟨y,w,o,a⟩ := issue facts c t (all s) (slot s) inside link col
  have nz : J ≠ R.zero := by
    intro j
    have g : J = G.zero := j.trans f.p.zero.symm
    have l : R5TRRank.level.get G.ar.raw J = grade G n := gradeJ
    exact G.ar.succ_ne _ (l.symm.trans ((R5TRRank.equations facts G J).1 g))
  have lim : limit R r = s := by
    refine le_antisymm (le_of_not_gt fun l => nz ?_) ?_
    · exact (emptyIff R facts _ _ _ _ ((slot_of_column R facts col _).symm.trans dst)).1 l
    rw [show s = 0 from zero.symm]; exact R.M.zero _
  refine ⟨q,tok,_,all,?_,t,?_,(bottomAt W F f cmp t _).mpr o,a _ _ ?_ ?_,
    fun j => noSameGrade D facts c all tok j cmp⟩
  · intro p'
    exact p'.2 _ _ (G.ar.lt_succ G.zero) (by rw [slot,slot])
  · rw [aliasMother]; exact w
  · rw [lim]
    exact ⟨⟨_,_,dst,by rw [gradeJ]; exact G.ar.linear.irrefl _⟩,fun _ l => (G.ar.zero _ l).elim⟩
  rw [lim]; exact pt

end
end R5TRFibres
