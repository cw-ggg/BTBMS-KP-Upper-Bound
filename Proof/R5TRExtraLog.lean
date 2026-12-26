import R5TRExtraLogLocate
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRExtraLog
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5WCode Encodable Denumerable
open OmegaY.PTO.Gap.SetTree (Term pair_inj)
open R5TRRegistration (Prefix data free stamp Closed Step Sent step_iff motherInj dataInj
  idxLow closedLow stepLow prefixLow dataLow motherLow sentLow Root rootLow)
open R5TRLater.Proposal (Extra)
open R5TRAssembly.Request (allSlots)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R)

open R5TRRegistration (Written aliasMother)
open R5TRFibres (axis axisPaid stamped tokens tokenAt)
open R5TRPropagate (Window)
open R5TRAssembly (Start)
variable {f} {W : Window G} {F : M.F} {s a b i : M.N} {q tok d e : M.R}
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q tok

/-- Even if a request has more than one all-slots encoding, the set of
possible mothers is exact. A physical step is still required separately. -/
theorem dispatchAll : Dispatch f s a b d σ ↔ ∃ i, G.col (G.col q i) G.zero = mother G s a d := by
  constructor
  · rintro (h|⟨q',_,i,z,h⟩)
    · exact (R5TRAssembly.Request.sent.mp h).1
    exact ⟨i,(R5TRSibling.sameMothers (G.pair_eq z).1 i).trans h⟩
  rintro ⟨i,h⟩
  exact .inr ⟨q,tok,i,rfl,h⟩

/-- Recover the actual earlier issuer and the physical edge of a terminal stamp. -/
theorem recover (c : Chart G (axis W) (Update f) F)
    (v : G.edge F (stamp G σ) (mother G s b e)) :
    ∃ i a d β, G.col (G.col q i) G.zero = mother G s a d ∧
      (axis W).has β ∧ (axis W).lt β (stamp G σ) ∧ G.edge F β (mother G s a d) ∧
      Step f s a b ∧ Grow f (stamp G σ) (mother G s a d) (mother G s b e) := by
  obtain ⟨_,_,gr,past⟩ := (chartAt c (stamped W _)).mp v
  obtain ⟨_,_,_,_,_,_,hp,he,_,_,st,z⟩ := id gr
  obtain ⟨rfl,rfl,rfl⟩ := motherInj he
  obtain ⟨i,eq⟩ := dispatchAll.mp (dispatchOfStamp f z)
  rcases past with ⟨_,_,w⟩|⟨β,g,h,l⟩
  · exact (G.ar.succ_ne _ (G.numeral_inj (G.pair_eq w).1)).elim
  rw [hp] at g gr
  exact ⟨i,_,_,β,eq,h,l,g,st,gr⟩

/-- The token is computed on this chart. The result is a write on that same chart. -/
theorem issue (facts : Facts M) (c : Chart G (axis W) (Update f) F)
    (t : G.edge (tokens W F) Q tok) (eq : G.col (G.col q i) G.zero = mother G s a d)
    (link : Link R (f.p.stateAt s) b a) :
    ∃ e, G.edge F (stamp G σ) (mother G s b e) ∧
      Grow f (stamp G σ) (mother G s a d) (mother G s b e) := by
  obtain ⟨β,⟨hb,w⟩,lt⟩ := ((tokenAt _ _ _ _).mp t).1 (G.pack i G.zero)
  rw [R5TRAssembly.Request.motherAt,Ground.pack,G.ar.raw.left_pair,eq] at w
  have st := (step_iff f facts _ _ _).mpr link
  have z : Dispatch f s a b d σ := dispatchAll.mpr ⟨i,eq⟩
  obtain ⟨L,D,A,E,B,rfl,rfl,_,pre,last,sig,g⟩ := extendEdge facts c hb w (stamped W _) lt st z
  exact ⟨_,g,_,_,_,_,_,_,rfl,by rw [last],pre,sig,by rwa [last],by rw [last]; exact .inr ⟨_,rfl,z⟩⟩

theorem exactRange (facts : Facts M) (c : Chart G (axis W) (Update f) F)
    (t : G.edge (tokens W F) Q tok) :
    (∃ e, G.edge F (stamp G σ) (mother G s b e)) ↔
      ∃ i a d, G.col (G.col q i) G.zero = mother G s a d ∧ Link R (f.p.stateAt s) b a := by
  constructor
  · rintro ⟨e,v⟩
    obtain ⟨i,a,d,_,eq,_,_,_,st,_⟩ := recover c v
    exact ⟨i,a,d,eq,(step_iff f facts _ _ _).mp st⟩
  rintro ⟨i,a,d,eq,l⟩
  obtain ⟨e,g,_⟩ := issue facts c t eq l
  exact ⟨e,g⟩

/-- The initial free row has precisely the original closed-root children. -/
theorem firstIff (facts : Facts M) (c : Chart G (axis W) (Update f) F) :
    (∃ d, G.edge F (free G (G.numeral G.zero)) (mother G s b d)) ↔
      ∃ a, Closed f s a ∧ Step f s a b := by
  have ht : (axis W).has (free G (G.numeral G.zero)) := .inl ⟨_,rfl,rfl⟩
  constructor
  · rintro ⟨d,g⟩
    obtain ⟨_,r,⟨_,L,D,A,_,_,rfl,y,_,_,st,_⟩,past⟩ := (chartAt c ht).mp g
    obtain ⟨rfl,rfl,_⟩ := motherInj y
    rcases past with ⟨⟨_,_,_,_,eq⟩,_⟩|⟨_,_,_,l⟩
    · have zero : L = 0 := (dataInj (motherInj eq).2.2).1.trans (f.p.zero.trans R.z)
      subst L
      exact ⟨_,(unpack f r).1,st⟩
    rcases l with ⟨_,⟨_,_,e⟩|⟨_,_,p,_⟩⟩|⟨_,⟨_,_,e⟩,_⟩
    · exact (G.ar.succ_ne _ (G.numeral_inj (G.pair_eq e).1)).elim
    · exact (p.1 rfl).elim
    exact (G.ar.succ_ne _ (G.numeral_inj (G.pair_eq e).1)).elim
  rintro ⟨a,cl,st⟩
  obtain ⟨_,_,_,_,_,_,g⟩ := firstEdge facts c ht cl st
  exact ⟨_,g⟩

/-- A same-level child signed here cannot have the old registration, even if
an alternative prefix with the same visible coordinates was used. -/
theorem sameLevel (facts : Facts M) (c : Chart G (axis W) (Update f) F)
    (t : G.edge (tokens W F) Q tok) (eq : G.col (G.col q i) G.zero = mother G s a d)
    (link : Link R (f.p.stateAt s) b a) (same : R.left a = R.left b) :
    ∃ e, G.edge F (stamp G σ) (mother G s b e) ∧ Registered f (mother G s b e) ∧
      ¬ R5TRRegistration.Registered f (mother G s b e) := by
  obtain ⟨e,g,gr⟩ := issue facts c t eq link
  refine ⟨e,g,chartRegistered c (stamped W _) g,?_⟩
  obtain ⟨_,L,D,A,E,B,p,y,pre,tag,_⟩ := gr
  obtain ⟨rfl,rfl,_⟩ := motherInj p
  obtain ⟨_,rfl,rfl⟩ := motherInj y
  intro reg
  have log := R5TRRegistration.unpack f ((R5TRRegistration.table_iff f _).mpr reg)
  obtain ⟨_,_,_,_,z⟩ := log.2 L (R.M.lt_next _)
  rw [tag,←pre.1 _ le_rfl] at z
  obtain ⟨_,_,_,_,_,inside⟩ := R5TRAssembly.Request.sent.mp (R5TRRegistration.sentOfStamp f z)
  exact R5TRLater.outside facts same inside

/-- A single written mother suffices. No chosen or descending stream is assumed. -/
theorem repeatMother (facts : Facts M) (c : Chart G (axis W) (Update f) F)
    (w : Written G (axis W) F (mother G s a d)) (link : Link R (f.p.stateAt s) b a)
    (same : R.left a = R.left b) :
    ∃ q tok e, (∀ i, G.col (G.col q i) G.zero = mother G s a d) ∧
      G.edge (tokens W F) (allSlots G q) tok ∧
      G.edge F (stamp G (G.pair (allSlots G q) tok)) (mother G s b e) ∧
      Registered f (mother G s b e) ∧ ¬ R5TRRegistration.Registered f (mother G s b e) := by
  let x := name G s a G.zero d
  obtain ⟨q,h⟩ := G.of_bits (P:=fun _ j => M.lower j x) (fun _ j => (num j).mem (Real.const _))
  have eq (i) : G.col (G.col q i) G.zero = mother G s a d := by
    rw [show G.col q i = x from M.real_ext (h i)]; exact aliasMother ..
  obtain ⟨tok,t,_⟩ := R5TRAssembly.Request.grant G W F (t:=allSlots G q) (fun i => by
    rw [R5TRAssembly.Request.motherAt,eq]; exact w)
  obtain ⟨e,g⟩ := sameLevel facts c t (eq G.zero) link same
  exact ⟨q,tok,e,eq,t,g⟩

namespace Example
open R5TRLater.Example (addr addrEq links transferLink inFrame)
local notation "numR" => OmegaY.PTO.Sentence.num
variable {p : R5TRClock.Path 2 G} (g : Frame p R)

/-- The two moves of the height-two seed with indices 2 and 2. The old chart
has no alias at this address. The new chart contains the free and signed edges. -/
theorem twoSteps (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G)
    (one : g.p.indexAt G.zero = numR R.toRaw 2)
    (two : g.p.indexAt (G.succ G.zero) = numR R.toRaw 2) :
    let old := Start.actual g facts w sch
    let s := G.succ (G.succ G.zero)
    let a := numR R.toRaw (encode (addr 1))
    let b := numR R.toRaw (encode (addr 2))
    ∃ F q tok d e, Chart G (axis old.W) (Update g) F ∧
      G.edge F (free G (G.numeral G.zero)) (mother G s a d) ∧
      (∀ i, G.col (G.col q i) G.zero = mother G s a d) ∧
      G.edge (tokens old.W F) (allSlots G q) tok ∧
      G.edge F (stamp G (G.pair (allSlots G q) tok)) (mother G s b e) ∧
      Registered g (mother G s b e) ∧ ¬ R5TRRegistration.Registered g (mother G s b e) ∧
      ∀ e', ¬ Written G (axis old.W) old.F (mother G s b e') := by
  intro old s a b
  obtain ⟨state,_,hw,link,no,_⟩ := inFrame old one two
  have first := transferLink facts R links.1
  rw [←state] at first
  let o := Codes.numeral (encode (addr 0))
  let u := Codes.numeral (encode (addr 1))
  let v := Codes.numeral (encode (addr 2))
  have geom := transfer facts R ((o.left.eq u.left).and (u.left.eq v.left)) (by
    intro i
    simp only [num_std]
    exact ⟨(addrEq 0).trans (addrEq 1).symm,(addrEq 1).trans (addrEq 2).symm⟩) R.zero
  have cl := (R5TRLater.sameLevel old first geom.1).mp hw
  obtain ⟨F,c⟩ := build g sch (axisPaid old.W)
  obtain ⟨d,h⟩ := (firstIff facts c).mpr ⟨_,cl,(step_iff g facts _ _ _).mpr first⟩
  obtain ⟨q,tok,e,eq,t,v',r,n⟩ := repeatMother facts c ⟨_,.inl ⟨_,rfl,rfl⟩,h⟩ link geom.2
  exact ⟨F,q,tok,d,e,c,h,eq,t,v',r,n,no⟩
end Example
end
end R5TRExtraLog
