import R5TRSiblingPool
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRSibling
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRAssembly.Request (allSlots)
open R5WCode Encodable Denumerable
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {facts : Facts M} {a : Start f facts} {r : Span a} {q tok d e : M.R} {s b u j : M.N}
  {X : Type} {Γ : Ctx M X} {x y z p α β : M.R} {k l i : M.N}
open R5TRLastWord

local notation "Q" => allSlots G q
local notation "σ" => G.pair Q tok
local notation "D" => dictionary a.W f facts

/-- Both kinds of receipt have the same physical chain, ordered earlier names and final stamp. -/
def Receipt (a : Start f facts) (α y : M.R) := ∃ s L U A,
  y = mother G s (R.M.atIndex U (R.M.S L)) (data G (R.M.S L) U A) ∧
  Chain f s (R.M.S L) U ∧ G.col A L = stamp G α ∧
  ∀ i, i < L → (axis a.W).has (G.col A i) ∧ (axis a.W).lt (G.col A i) (stamp G α)

theorem receipt (t : G.edge (tokens a.W a.F) Q tok) (h : ((pool a).row q).has x) :
    Receipt a σ (G.col x G.zero) := by
  rcases (member t).mp h with orig|⟨_,p,b,prev,lt,g⟩
  · rw [Request.poolAt,actualBottom facts a.writes _ t] at orig
    have w := orig.2
    have reg := chartRegistered a.writes (stamped _ _) w
    obtain ⟨_,_,⟨s,L,_,_,U,A,_,e,_,sig,_⟩,_⟩ := (chartAt a.writes (stamped _ _)).mp w
    rw [e] at w reg
    have order := sorted a.writes _ (stamped _ _) _ _ _ _ w
    refine ⟨s,L,U,A,e,chain (unpack f ((table_iff f _).mpr reg)),sig,fun i li => ?_⟩
    exact ⟨(order _ (li.trans (R.M.lt_next _))).1,by rw [←sig]; exact (order L (R.M.lt_next L)).2.2 i li⟩
  obtain ⟨s,L,C,A,U,B,rfl,e,pre,sig,st,_⟩ := g
  have reg := chartRegistered a.writes prev.1 prev.2
  have log := unpack f ((table_iff f _).mpr reg)
  refine ⟨s,L,U,B,e,(chain log).extend pre st,sig,fun i li => ?_⟩
  rw [←pre.2 i li]
  exact before a prev lt (k:=R.S (program pr_number R (R.M.atIndex C i)))
    ⟨_,_,_,_,i,rfl,log,li,rfl,rfl⟩

open R5TRNest (witness Test LinkAt seekAt idAt node readAns)
theorem locateChain (facts : Facts M) {s L U j k H : M.N} (l : Chain f s L U)
    (v : f.At s (R.M.atIndex U L) (R.S j) k H) :
    ∃ i, i < L ∧ k = R.S (program pr_number R (R.M.atIndex U i)) ∧
      program pr_resolve R (R.pair (R.M.atIndex U L) (program pr_number R (R.M.atIndex U i))) =
        R.S (R.M.atIndex U i) := by
  obtain ⟨i,u⟩ := witness facts (f.p.valid s) U L j k H
  unfold Test LinkAt seekAt idAt node at u
  simp only [R.get] at u
  obtain ⟨c,t,r⟩ := l.1
  refine ⟨i,u (by rw [R.z]; exact ((readAns facts t).1 r).trans R.z) v ?_⟩
  intro lt
  obtain ⟨d,B,w,e,g⟩ := l.2 i lt
  rw [congrFun R.s i]
  exact ⟨(readAns facts w).2 _ _ e,g⟩

variable {H : M.N}
theorem first (t : G.edge (tokens a.W a.F) Q tok) (h : ((pool a).row q).has x) :
    ∃ k H, R5TRPropagate.entry R (col f x) (program pr_skip R (col f x)) = R.S (R.pair k H) ∧
    AtName f (G.col x G.zero) k (stamp G σ) := by
  obtain ⟨s,L,U,A,eq,c,sig,_⟩ := receipt t h
  obtain ⟨_,_,_,e,g⟩ := R5TRBooks.source f (sourced h)
  have w := eq
  rw [e,aliasMother] at w
  obtain ⟨rfl,rfl,rfl⟩ := motherInj w
  obtain ⟨_,J,r,l,_⟩ := c.2 L (R.M.lt_next _)
  obtain rfl := R.succ_injective (r.symm.trans g)
  refine ⟨_,J,?_,_,_,_,_,L,eq,c,R.M.lt_next _,rfl,sig⟩
  unfold R5TRPropagate.entry
  rw [←(firstLaw R facts _).2.2.2]; exact l

theorem visible (t : G.edge (tokens a.W a.F) Q tok) (h : ((pool a).row q).has x)
    (l : program pr_skip R (col f x) ≤ j)
    (e : R5TRPropagate.entry R (col f x) j = R.S (R.pair k H)) :
    ∃ z, AtName f (G.col x G.zero) k z ∧ (axis a.W).has z ∧
      (z = stamp G σ ∨ (axis a.W).lt z (stamp G σ)) ∧
      G.col ((dictionary a.W f facts).data (G.col x G.zero)) k = z := by
  rcases l.eq_or_lt with rfl|lt
  · obtain ⟨_,_,u,v⟩ := first t h
    have b := congrArg R.left (R.succ_injective (e.symm.trans u))
    rw [R.left_pair,R.left_pair] at b
    rw [b]
    exact ⟨_,v,stamped _ _,.inl rfl,readName facts v (stamped _ _)⟩
  rcases R5TRTrack.view R j with he|⟨r,rfl⟩
  · rw [he,R.z] at lt; exact ((R.M.zero _).not_gt lt).elim
  obtain ⟨s,L,U,A,eq,c,sig,ord⟩ := receipt t h
  obtain ⟨_,_,_,n,g⟩ := R5TRBooks.source f (sourced h)
  have w := eq
  rw [n,aliasMother] at w
  obtain ⟨rfl,rfl,rfl⟩ := motherInj w
  obtain ⟨i,u,k',_⟩ := locateChain facts c ((slot_of_column R facts g _).trans e)
  have ref : AtName f (G.col x G.zero) k (G.col A i) := ⟨_,_,_,_,i,eq,c,u,k',rfl⟩
  rcases R.M.cleave u with li|rfl
  · exact ⟨_,ref,(ord i li).1,.inr (ord i li).2,readName facts ref (ord i li).1⟩
  rw [sig] at ref
  exact ⟨_,ref,stamped _ _,.inl rfl,readName facts ref (stamped _ _)⟩

theorem headLetter (t : G.edge (tokens a.W a.F) Q tok) (h : ((pool a).row q).has x)
    (r : Reads f D (firstKey f x) y) : G.col y (R.S R.zero) = named G (stamp G σ) := by
  obtain ⟨k,H,e,v⟩ := first t h
  obtain ⟨s,b,d,n,g⟩ := R5TRBooks.source f (sourced h)
  have u := readName facts v (stamped a.W _)
  rw [n,aliasMother] at u
  obtain ⟨_,_,_,rfl,_,rfl,l,_⟩ := R5TRTrack.parent R facts (f.p.valid s)
    ((slot_of_column R facts g _).trans e)
  rw [←u]
  refine earlier f facts ((onSource n g).mp r) ((frontAt R facts _ _ _ _ _ R.zero e).1) ?_
  rw [R5TRSplit.owner,R.s,R.M.lt_next_iff,R.M.next]; exact l

theorem endAt (hm : 2 ≤ m) (h : ((pool a).row q).has x) :
    R5TRPropagate.entry R (col f x)
      (R5TRTerminal.pos R (col f x) (OmegaY.PTO.Sentence.num G.ar.raw m)) = R.zero := by
  obtain ⟨s,b,d,_,g⟩ := R5TRBooks.source f (sourced h)
  rw [R5TRTerminal.exhausted f facts hm g]; exact R5TRTerminal.end_read facts R _

/-- A read of actual issued tails. The relation compares words, not witnesses. -/
def tails (a : Start f facts) (q : M.R) : Axis M where
  has y := ∃ x, ((pool a).row q).has x ∧ Reads f (dictionary a.W f facts) (firstKey f x) y
  lt := (dictionary a.W f facts).Lt

theorem tailsDefined (a : Start f facts) (q : M.R) : (tails a q).Defined := by
  refine ⟨?_,(dictionary a.W f facts).ltLow⟩
  intro _ _ _ y
  refine exR ?_
  intro _ _ _ h _ x
  exact (((pool a).input.defined a.H q).has x).and
    ((firstKeyLow f (real x)).binary (real (h.real y)) (readsLow f (dictionary a.W f facts)))

open OmegaY.PTO.Gap.SetTree (Term)

def tailRead (a : Start f facts) (q : M.R) : R5TRTerminal.Read G (tails a q) ((pool a).row q) := by
  let P (z x : M.R) := Reads f (dictionary a.W f facts) (firstKey f x) z
  have low : Binary (M:=M) P := fun z x => (firstKeyLow f (real x)).binary (real z) (readsLow f (dictionary a.W f facts))
  refine ⟨graph G low,?_,?_⟩
  · rintro z ⟨x,h,t⟩
    exact ⟨x,h,(graphAt G low _ _).mpr t⟩
  intro u v x y _ _ lt _ _ g h
  exact (comparison (a:=a) ((graphAt G low _ _).mp g) ((graphAt G low _ _).mp h)).mpr lt

/-- The physical comparison of issued tails pays their spelling axis. -/
theorem paidTails (a : Start f facts) (q : M.R) (h : ¬ (pool a).bad q) :
    InternalWF M (tails a q).has (tails a q).lt :=
  (tailRead a q).wf (tailsDefined a q) (R5TRTerminal.wf_of_good a.w ((pool a).input.defined a.H q) h)

theorem opening (h : Reads f (dictionary a.W f facts) (firstKey f x) z) :
    G.col z R.zero = embed G (stop G) := by
  obtain ⟨_,_,_,l,_,_,_,_,w⟩ := h
  exact R5TRLastWord.start f w (measure R facts _ l _ R.zero).2.2.1

/-- Mixed old / new comparisons after cancelling the actual common stamp. -/
theorem payload (t : G.edge (tokens a.W a.F) Q tok)
    (hx : ((pool a).row q).has x) (hy : ((pool a).row q).has y)
    (r : Reads f D (firstKey f x) p) (w : Reads f D (firstKey f y) z) :
    ((pool a).row q).lt x y ↔ Trail D (fun n => G.col p (R.S (R.S n)))
      (fun n => G.col z (R.S (R.S n))) :=
  (comparison r w).trans ((trail R).trans ((strip R
    ((opening (a:=a) r).trans (opening (a:=a) w).symm) (mem r _)).trans (strip R
    ((headLetter t hx r).trans (headLetter t hy w).symm) (mem r _))))

/-- The new branch cannot be selected by the old price carrier. -/
theorem unsupported (price : a.P = R5TRPrice.price f a.W a.F a.w)
    (h : Extended a α (G.col x G.zero)) : ¬a.P.has x := by
  obtain ⟨_,_,_,_,g⟩ := h
  rw [price]
  intro hx
  obtain ⟨_,b,u,w⟩ := (domainAt a.W a.F f _).mp hx
  exact notRegistered facts g (chartRegistered a.writes u w)


/-- Support for the size order only. This graph is never used as an Update chart. -/
def Mark (a : Start f facts) (tag p : M.R) := G.edge a.F tag p ∨
  ∃ q tok, G.edge (tokens a.W a.F) (allSlots G q) tok ∧
    tag = stamp G (G.pair (allSlots G q) tok) ∧ Extended a (G.pair (allSlots G q) tok) p

theorem markLow (a : Start f facts) : Binary (M:=M) (Mark a) := by
  intro _ _ _ _ t y
  refine (G.edge_def (Term.const _) t y).or (exR ?_)
  intro _ _ _ h _ v
  refine exR ?_
  intro _ _ _ l _ b
  have u := Request.low G (real (l.real v))
  have d := u.pair G (real b)
  have m := h.trans l
  exact (u.edge G (real b) (Term.const _)).and (((real (m.real t)).eq ((Real.const _).pair G d)).and
    (d.binary (real (m.real y)) (extendedLow a)))

def tie (a : Start f facts) := R5TRPrice.price f a.W (graph G (markLow a)) a.w

theorem supports (a : Start f facts) : (tie a).has x ↔
    M.upper x (domain a.W a.F f) ∨ ∃ q, ((pool a).row q).has x := by
  rw [tie,R5TRPrice.price,R5TRPrice.priority]
  dsimp only
  rw [domainAt,domainAt]
  constructor
  · rintro ⟨src,t,ht,g⟩
    rcases (graphAt G (markLow a) _ _).mp g with k|⟨v,b,s,_,e⟩
    · exact .inl ⟨src,t,ht,k⟩
    exact .inr ⟨v,(member s).mpr (.inr ⟨src,e⟩)⟩
  rintro (⟨src,t,ht,g⟩|⟨q,h⟩)
  · exact ⟨src,t,ht,(graphAt G (markLow a) _ _).mpr (.inl g)⟩
  obtain ⟨tok,h',src,g⟩ := (graphAt G (memberLow a) _ _).mp h
  refine ⟨src,_,stamped _ (G.pair (allSlots G q) tok),(graphAt G (markLow a) _ _).mpr ?_⟩
  exact g.imp_right fun w => ⟨q,tok,h',rfl,w⟩

theorem tiePaid (a : Start f facts) : Paid (tie a) := R5TRPrice.paid ..

theorem unchanged (price : a.P = R5TRPrice.price f a.W a.F a.w) : (tie a).lt = a.P.lt := by
  rw [price]; rfl

theorem choice (a : Start f facts) (bad : (pool a).bad q) : ∃! w, Chosen G (tie a) ((pool a).row q) w :=
  chooseBad G _ _ (tiePaid a) ((pool a).input.defined a.H q)
    (fun _ h => (supports a).mpr (.inr ⟨q,h⟩)) bad
end
end R5TRSibling
