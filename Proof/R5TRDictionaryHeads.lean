import R5TRDictionaryPayload
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4000
namespace R5TRDictionary
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRTrack R5TRSplit R5TRLastWord R5TRNeighbors
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) (facts : Facts M)
  {D : Frozen G} {p q x y : M.R} {a b H J i : M.N}
open R5TRRegistration R5TRFibres R5TRAssembly
open R5TRPropagate (Window Table limit entry)
open R5TRBooks (domain domainAt col)
variable {f facts} {A : Start f facts} {j s k l : M.N} {u v α : M.R}
local notation "κ" => R5TRAssembly.Span.key A
local notation "K" => Table.key (G:=G)
local notation "dom" => domain A.W A.F f

theorem whole {d : M.R} (e : x = name G s a (limit R (col f x)) d) (h : f.At s a j k H) :
    A.D.Whole R (G.col x G.zero) a H (κ x j) := by
  have w := R5TRAssembly.Span.keyAt (a:=A) e h
  have m : G.col x G.zero = mother G s a d := by rw [e,aliasMother]
  rwa [m]

theorem segment (h : M.upper x dom) (r : Reads f A.D (K x i) u)
    (e : entry R (col f x) i = R.S (R.pair k H)) :
    ∃ w, Reads f A.D (K x (R.S i)) w ∧ Segment A.D R (κ x i) H
      (fun n => G.col u (R.S (R.S n))) (fun n => G.col w (R.S n)) := by
  obtain ⟨s,a,d,z,w,t,l,g,_,b,c,p,q⟩ := slotWord facts h r e
  have same : z = κ x i := (A.D.existsWhole ..).unique g (whole t l)
  subst z
  refine ⟨w,b,⟨_,_,g⟩,fun _ => mem r _,?_,q⟩
  intro n le
  rcases le.eq_or_lt with rfl|lt
  · exact p.trans (A.D.padded f facts g (by rw [R.less]; exact lt_irrefl _)).symm
  exact c _ lt

theorem heads (real : A.L = L f A.W facts) (h : M.upper x dom) (g : M.upper y dom)
    (e : (A.B α).head R x i k H) (d : (A.B α).head R y j l J)
    (a : Ref f (G.col x G.zero) k (stamp G α)) (b : Ref f (G.col y G.zero) l (stamp G α)) :
    (A.B α).lt x i y j ↔ A.D.Lt (κ x i) (κ y j) ∨
      κ x i = κ y j ∧ (A.B α).lt x (R.S i) y (R.S j) := by
  obtain ⟨u,r⟩ := readExists A.D h i
  obtain ⟨v,t⟩ := readExists A.D g j
  obtain ⟨u',r',z⟩ := segment h r e
  obtain ⟨v',t',w⟩ := segment g t d
  obtain ⟨_,a'⟩ := nextHead facts A.writes h i
  obtain ⟨_,b'⟩ := nextHead facts A.writes g j
  have hx := R5TRBooks.memHead A.W A.F f A.writes h (b:=stamp G α) (.inr ⟨_,_,e,a⟩)
  have hy := R5TRBooks.memHead A.W A.F f A.writes g (b:=stamp G α) (.inr ⟨_,_,d,b⟩)
  change G.edge (R5TRBooks.compare A.W f A.L) (K x i) (K y j) ↔ _ ∨ _ ∧
    G.edge (R5TRBooks.compare A.W f A.L) (K x (R.S i)) (K y (R.S j))
  rw [real]
  exact ((agreement facts A.writes h g hx hy).trans ((onReads facts r t).trans
    ((skipHead facts A.writes h g r t hx hy).trans (payload f facts z w)))).trans
    (or_congr Iff.rfl (and_congr Iff.rfl ((agreement facts A.writes h g a' b').trans
      ((onReads facts r' t').trans (skipOpen facts r' t'))).symm))

theorem commonLog {d : M.R} (h : Written G (axis A.W) A.F (mother G s a d))
    (src : f.At s a i k H) (dst : f.At s a j l J) :
    OldOrder A.D R (mother G s a d) a H J := by
  obtain ⟨tag,mem,edge⟩ := h
  obtain ⟨_,L,U,B,log,eq⟩ := chartRegistered A.writes mem edge
  obtain ⟨rfl,rfl,rfl⟩ := motherInj eq
  intro t x y left right lt old
  obtain ⟨u,hu,e,_⟩ := oldIndex facts log src left (lt.trans old)
  obtain ⟨v,hv,g,_⟩ := oldIndex facts log dst right old
  have ord := R5TRBooks.sorted A.writes tag mem _ _ _ _ edge
  unfold Start.D
  rw [e,g,atName facts A.writes mem edge log hu,atName facts A.writes mem edge log hv]
  apply (ord v hv).2.2 u
  rw [e,g,owner,owner,R.s] at lt
  have smaller := (R.M.next _ _).mp (R.M.lt_next_iff.mp lt)
  rcases lt_trichotomy u v with w|rfl|w
  · exact w
  · exact (lt_irrefl _ smaller).elim
  exact (smaller.not_ge ((log.record facts).increasing facts _ _ w hu.le).le).elim

theorem rebase {d : M.R} (h : M.upper x dom) (e : x = name G s a (limit R (col f x)) d)
    (src : f.At s a i k H) (dst : f.At s a j l J) (lt : Before R H J) :
    A.D.Lt (κ x i) (κ x j) := by
  have written := ((domainAt _ _ _ _).mp h).2
  rw [e,aliasMother] at written
  have u := R5TRAssembly.Span.keyAt (a:=A) e src
  have v := R5TRAssembly.Span.keyAt (a:=A) e dst
  obtain ⟨t,eq,diff⟩ := discrepancy facts lt
  exact ⟨t,fun n w => rawEq f u v (eq _ (by rwa [R.less] at w)),
    rawStrict f facts u v (commonLog written src dst) diff⟩

theorem dictionary (real : A.L = L f A.W facts) (α : M.R) :
    R5TRAssembly.Span.Dictionary A α :=
  ⟨fun _ _ _ _ _ _ _ _ h e u v => rebase h e v u,
    fun _ _ _ _ _ _ _ _ => heads real⟩

theorem actual (f : Frame path R) (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G)
    (α : M.R) : R5TRAssembly.Span.Dictionary (Start.actual f facts w sch) α :=
  dictionary rfl α

/-- The original common cut comparison and the successor test use one graph. -/
theorem atCut (real : A.L = L f A.W facts) (h : M.upper x dom) (g : M.upper y dom)
    (z : M.R) (r : Reads f A.D (K x (R5TRBooks.pos f z x)) u)
    (t : Reads f A.D (K y (R5TRBooks.pos f z y)) v) (α : M.R) :
    G.edge (R5TRBooks.relation f A.cmp z) α (G.pair x y) ↔ A.D.Lt u v := by
  rw [Start.cmp,real]
  exact R5TRLastWord.atCut facts A.writes h g r t α
end
end R5TRDictionary
