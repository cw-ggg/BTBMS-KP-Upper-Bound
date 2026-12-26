import R5TRLastWordSlot
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRLastWord
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback R5TRSplit
open Primrec (fst snd const)
noncomputable section
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window Table limit)
open R5TRBooks
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R) (D : Frozen G)
variable {D} {u v p : M.R} {a H i k B j : M.N} (facts : Facts M)
variable {f} {W : Window G} {F : M.F} {x b y d : M.R}
local notation "A" => frozen W f facts
local notation "K" => Table.key (G:=G)
open R5TRPropagate (entry event last)
local notation "T₀" => L f W facts
local notation "C₀" => C f W facts

variable {q tok α s : M.R} {J : M.F}

/-- All aliases in the chart domain, including those no longer selected. -/
theorem onDomain (c : Chart G (axis W) (Update f) F) (h : M.upper x (domain W F f))
    (g : M.upper y (domain W F f)) (s : M.R) :
    Agreement W f facts x y (pos f s x) (pos f s y) := by
  obtain ⟨_,a⟩ := cutHead facts c h s
  obtain ⟨_,t⟩ := cutHead facts c g s
  exact agreement facts c h g a t

theorem atCut (c : Chart G (axis W) (Update f) F) (h : M.upper x (domain W F f))
    (g : M.upper y (domain W F f)) (r : Reads f A (K x (pos f s x)) u)
    (t : Reads f A (K y (pos f s y)) v) (α : M.R) :
    G.edge (relation f C₀ s) α (G.pair x y) ↔ (A).Lt u v := by
  rw [relationAt]
  exact (onDomain facts c h g s).trans (onReads facts r t)

local notation "firstCut" => event G G.zero false
local notation "bottomPool" => bottom W F f (relation f C₀ firstCut)

theorem firstRead (c : Chart G (axis W) (Update f) F) (e : G.edge (tokens W F) q tok)
    (h : ((bottomPool).row q).has x) :
    M.upper x (domain W F f) ∧ ∃ u, Reads f A (K x (program pr_skip R (col f x))) u := by
  obtain ⟨z,w⟩ := (actualBottom facts c _ e x).mp h
  have r := (domainAt W F f x).mpr ⟨z,_,stamped W _,w⟩
  exact ⟨r,readExists A r _⟩

theorem firstPool (c : Chart G (axis W) (Update f) F) (e : G.edge (tokens W F) q tok)
    (h : ((bottomPool).row q).has x) (g : ((bottomPool).row q).has y)
    (r : Reads f A (K x (program pr_skip R (col f x))) u)
    (t : Reads f A (K y (program pr_skip R (col f y))) v) :
    ((bottomPool).row q).lt x y ↔ (A).Lt u v := by
  have eq (z) : pos f firstCut z = program pr_skip R (col f z) := by
    rw [finitePos,Ground.zero,f.p.zero,R5TRPropagate.starts R facts]
  rw [←eq] at r t
  exact atCut facts c (firstRead facts c e h).1 (firstRead facts c e g).1 r t q

variable (w : HasW G)
local notation "endPool" => finish W F f (live W F f J w) (relation f C₀ (last G))

theorem finalRead (c : Chart G (axis W) (Update f) F) (h : ((endPool).row α).has x) :
    M.upper x (domain W F f) ∧ ∃ u, Reads f A (K x (limit R (col f x))) u ∧
      ∃ k H, entry R (col f x) (limit R (col f x)) = R.S (R.pair k H) ∧ H ≠ R.zero ∧
        G.col u (R.S R.zero) = named G (stamp G α) ∧ G.col u (two R) = embed G (stop G) := by
  rw [finishAt,liveAt] at h
  have z := (lastTag facts c h.1.1 _).mpr h.2
  rw [lastPos] at z
  obtain ⟨u,r⟩ := readExists A h.1.1 (limit R (col f x))
  rcases z with ⟨_,e⟩|⟨k,H,e,t⟩
  · exact (notAbsent W (stamped W _) e).elim
  have nz := (R5TRPropagate.emptyIff R facts _ _ _ _ e).2 rfl
  exact ⟨h.1.1,u,r,k,H,e,nz,namedAt facts c h.1.1 r e t,positive facts h.1.1 r e nz⟩

theorem lastCut (c : Chart G (axis W) (Update f) F)
    (h : ((endPool).row (G.pair q tok)).has x) (g : ((endPool).row (G.pair q tok)).has y)
    (r : Reads f A (K x (limit R (col f x))) u) (t : Reads f A (K y (limit R (col f y))) v) :
    ((endPool).row (G.pair q tok)).lt x y ↔ (A).Lt u v := by
  rw [←lastPos f] at r t
  exact atCut facts c (finalRead facts w c h).1 (finalRead facts w c g).1 r t _

/-- At simultaneous exhaustion the comparison is exactly comparison of the
original two bodies, with the original respective log and host address. -/
theorem bodies (c : Chart G (axis W) (Update f) F) (h : M.upper x (domain W F f))
    (g : M.upper y (domain W F f)) (l : entry R (col f x) i = R.zero)
    (p : entry R (col f y) j = R.zero) :
    ∃ s a d u t b e v,
      x = name G s a (limit R (col f x)) d ∧ y = name G t b (limit R (col f y)) e ∧
      program pr_column R (R.pair (f.p.stateAt s) a) = R.S (col f x) ∧
      program pr_column R (R.pair (f.p.stateAt t) b) = R.S (col f y) ∧
      (A).Whole R (mother G s a d) a (trunk R (f.p.stateAt s) a) u ∧
      (A).Whole R (mother G t b e) b (trunk R (f.p.stateAt t) b) v ∧
      (G.edge C₀ (K x i) (K y j) ↔ (A).Lt u v) := by
  obtain ⟨u,r⟩ := readExists A h i
  obtain ⟨v,t⟩ := readExists A g j
  obtain ⟨_,n,a,d,u',x',xcol,s,xu⟩ := exhausted facts h r l
  obtain ⟨_,m',b,e,v',y',ycol,w',yv⟩ := exhausted facts g t p
  refine ⟨_,_,_,_,_,_,_,_,x',y',xcol,ycol,s,w',?_⟩
  have u₀ := memHead W F f c h (b:=absent G) (.inl ⟨l,rfl⟩)
  have v₀ := memHead W F f c g (b:=absent G) (.inl ⟨p,rfl⟩)
  refine (agreement facts c h g u₀ v₀).trans ((onReads facts r t).trans
    ((skipHead facts c h g r t u₀ v₀).trans ?_))
  rw [trail R]
  simp only [xu,yv]

/-- A return to the current host in an offered height. The written alias
works simultaneously for every cursor, without changing request or log. -/
theorem issuedBlock (c : Chart G (axis W) (Update f) F) (e : G.edge (tokens W F) q tok)
    {z n : M.N} {gradeIndex : ℕ}
    (present : (T f A (axisPaid W) F gradeIndex).Offer (G.col q z))
    (eq : G.col q z = G.pair x (name G n a j d)) (src : f.At n a j k H)
    (l : i < count R a H) (link : Link R (f.p.stateAt n) (addrAt R a j H i) a) :
    let r := addrAt R a j H i
    let col₀ := body R a H i
    let B₀ := part R H (R.S (root R a H i)) (root R a H (R.S i))
    ∃ data₀, let y := name G n r (limit R col₀) data₀
             G.edge F (stamp G (G.pair q tok)) (mother G n r data₀) ∧
             ((bottomPool).row q).has y ∧ col f y = col₀ ∧
             ∀ cursor u, Reads f A (K y cursor) u ↔
               (A).Whole R (mother G n r data₀) r (cutRoot R col₀ cursor B₀) u := by
  obtain ⟨inside,col',_⟩ := rootAt facts src l
  obtain ⟨d',write,origin,_⟩ := issue facts c e present eq inside link col'
  let y := name G n (addrAt R a j H i) (limit R (body R a H i)) d'
  have z' : Static f y := ⟨_,_,_,_,rfl,col'⟩
  obtain ⟨_,_,_,u,v⟩ := R5TRBooks.source f z'
  obtain ⟨rfl,rfl,_,rfl⟩ := nameInj (show name G n _ _ d' = _ from u)
  refine ⟨d',write,(bottomAt W F f _ e y).mpr origin,R.succ_injective (v.symm.trans col'),?_⟩
  intro cursor u'
  rw [onSource (f:=f) (s:=n) (a:=addrAt R a j H i) (d:=d') (c:=body R a H i) rfl col',
    block,original facts src l]

/-- With one request and token, drop the common root opener and stamp.
The remaining comparison begins at the positive height, retaining all
later slots and body letters. -/
theorem lastPayload (c : Chart G (axis W) (Update f) F)
    (h : ((endPool).row (G.pair q tok)).has x) (g : ((endPool).row (G.pair q tok)).has y)
    (r : Reads f A (K x (limit R (col f x))) u) (t : Reads f A (K y (limit R (col f y))) v) :
    ((endPool).row (G.pair q tok)).lt x y ↔
      Trail A (fun i => G.col u (R.S (R.S i))) (fun i => G.col v (R.S (R.S i))) := by
  have lab {z} (a : ((endPool).row (G.pair q tok)).has z) :
      head W f (z,limit R (col f z)) (stamp G (G.pair q tok)) := by
    rw [finishAt,liveAt] at a
    have l := (lastTag facts c a.1.1 _).mpr a.2
    rw [lastPos] at l
    exact memHead W F f c a.1.1 l
  exact (lastCut facts w c h g r t).trans (skipHead facts c (finalRead facts w c h).1
    (finalRead facts w c g).1 r t (lab h) (lab g))
end
end R5TRLastWord
