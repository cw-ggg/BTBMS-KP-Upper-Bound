import R5TRLaterChart
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRLater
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


open R5TRLastWord
variable {x y z t : M.R}
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q tok

/-- Every member has a strict physical return into an actual slot of a
selected terminal mother. No grade or presentation test on the dummy word. -/
theorem strictReceipt (v : Chosen G a.P r.mothers q) (h : ((Request.pool a).row q).has y)
    (sign : G.edge (tokens a.W a.F) Q tok) :
    ∃ i s b d j k H u c e l J,
      (R5TRTerminal.selected G r.mothers q).has (G.col q i) ∧
      G.col (G.col q i) G.zero = mother G s b d ∧
      G.col Q (G.pack i j) = G.pair (G.numeral G.zero) (name G s b j d) ∧
      f.At s b j k H ∧ InHeight R (R.pair b j) u ∧
      y = name G s u (limit R c) e ∧ program pr_column R (R.pair (f.p.stateAt s) u) = R.S c ∧
      G.edge a.F (stamp G σ) (mother G s u e) ∧
      Grow f (stamp G σ) (mother G s b d) (mother G s u e) ∧
      f.At s u (program pr_skip R c) (R.S l) J ∧ program pr_resolve R (R.pair u l) = R.S b ∧
      M.pred lessIndex ((readings path).level J) ((readings path).level H) := by
  rw [Request.poolAt,actualBottom facts a.writes _ sign] at h
  obtain ⟨⟨c,s,u,e,rfl,g⟩,w⟩ := h
  rw [aliasMother] at w
  obtain ⟨_,_,⟨_,L,D,_,E,_,_,eq,_,_,st,_⟩,_⟩ := (chartAt a.writes (stamped a.W _)).mp w
  obtain ⟨rfl,rfl,_⟩ := motherInj eq
  have link := (step_iff f facts _ _ _).mp st
  obtain ⟨d,sent,gr⟩ := origin a link w
  obtain ⟨⟨i,mom⟩,j,k,H,src,inside⟩ := Request.sent.mp sent
  obtain ⟨c',_,J,l,col',head,rfl,res⟩ := link
  obtain rfl := R.succ_injective (g.symm.trans col')
  have dst := slot_of_column R facts g (program pr_skip R c)
  rw [←(firstLaw R facts _).2.2.2,head] at dst
  refine ⟨i,_,_,d,j,k,H,_,c,e,l,J,⟨v.1.1 i,i,rfl⟩,mom,?_,src,inside,rfl,g,w,gr,dst,res,?_⟩
  · rw [Request.atPair,Request.atSlot,mom]; rfl
  obtain ⟨u,p,t⟩ := f.returned facts src inside dst res
  have z := falls path facts s (addr R (R.M.atIndex D L) j)
    (addr R (program pr_relative R (R.pair (R.pair (R.M.atIndex D L) j) (R.M.atIndex E (R.M.S L)))) (program pr_skip R c))
  dsimp only at z
  rw [u,t] at z
  exact z p

theorem emptyRoot (h : r.mothers.has x) :
    R5TRPropagate.entry R (col f x) (r.p.cursor.atCut r.top x) = R.zero := by
  rcases h.2 with ⟨z,_⟩|⟨_,_,_,ref⟩
  · exact z
  have w := ((domainAt _ _ _ _).mp (r.sound.source x h.1.1)).2
  exact (notAbsent a.W (refMem a.writes w ref) rfl).elim

variable (a : Start f facts)

def Spells (x z : M.R) := ∃ s b d,
  x = name G s b (limit R (col f x)) d ∧
  a.D.Whole R (mother G s b d) b (R5TRLastWord.trunk R (f.p.stateAt s) b) z

theorem spellLow : Binary (M:=M) (Spells a) := by
  intro _ _ _ _ x z
  refine exN ?_
  intro _ _ _ k _ s
  refine exN ?_
  intro _ _ _ h _ b
  refine exR ?_
  intro _ _ _ l _ d
  have q := h.trans l
  have p := k.trans q
  have X := real (p.real x)
  have S := num (q.num s)
  have B := num (l.num b)
  have y := appLow (R:=R) (program_pr pr_level) ((f.stateLow S).pair G B)
  have i := appLow (R:=R) Raw.PR.id.right B
  have m := appLow (R:=R) (program_pr R5TRSplit.pr_lead)
    (appLow (R:=R) (program_pr pr_source) (y.pair G i))
  have u := appLow (R:=R) (program_pr pr_boundary) (y.pair G (i.pair G m))
  have t := appLow (R:=R) (program_pr R5TRSplit.pr_portion) (y.pair G ((i.next G).pair G u))
  simp only [Ground.pack,Ground.succ,f.p.pack,f.p.succ] at t
  exact (X.eq (nameLow S B (appLow (R:=R) (program_pr pr_zeros) (colLow f X)) (real d))).and
    (a.D.wholeLow R (motherLow G S B (real d)) B t (real (p.real z)))

variable {a} {r : Span a}

theorem functional (h : Spells a x z) (k : Spells a x t) : z = t := by
  obtain ⟨_,_,_,e,v⟩ := h
  obtain ⟨_,_,_,g,w⟩ := k
  obtain ⟨rfl,rfl,_,rfl⟩ := nameInj (e.symm.trans g)
  exact (a.D.existsWhole ..).unique v w

theorem total (h : r.mothers.has x) : ∃! z, Spells a x z := by
  obtain ⟨s,b,d,e,_⟩ := R5TRBooks.source f ((domainAt _ _ _ _).mp (r.sound.source x h.1.1)).1
  obtain ⟨z,v,_⟩ := a.D.existsWhole R (mother G s b d) b (R5TRLastWord.trunk R (f.p.stateAt s) b)
  have g : Spells a x z := ⟨_,_,_,e,v⟩
  exact ⟨z,g,fun _ t => functional t g⟩

theorem compare (actual : a.L = L f a.W facts) (v : r.mothers.has x) (h : r.mothers.has y)
    (p : Spells a x z) (w : Spells a y t) : r.mothers.lt x y ↔ a.D.Lt z t := by
  obtain ⟨_,_,_,u,_,_,_,l,ex,ey,_,_,wx,wy,cmp⟩ := bodies facts a.writes
    (r.sound.source x v.1.1) (r.sound.source y h.1.1) (emptyRoot v) (emptyRoot h)
  obtain rfl := functional p ⟨_,_,_,ex,wx⟩
  obtain rfl := functional w ⟨_,_,_,ey,wy⟩
  change r.p.cmp a r.top x y ↔ _
  rw [Page.cmp,Start.cmp,actual]
  exact cmp

theorem bottomCompare (actual : a.L = L f a.W facts) (sign : G.edge (tokens a.W a.F) Q tok)
    (h : ((Request.pool a).row q).has x) (k : ((Request.pool a).row q).has y)
    (p : Reads f a.D (Table.key (G:=G) x (program pr_skip R (col f x))) z)
    (w : Reads f a.D (Table.key (G:=G) y (program pr_skip R (col f y))) t) :
    ((Request.pool a).row q).lt x y ↔ a.D.Lt z t := by
  rw [Request.poolAt,Start.bottomCmp,Start.cmp,actual] at h k ⊢
  exact R5TRLastWord.firstPool facts a.writes sign h k p w

/-- A real coding all the actual body words, in the order specified by q. -/
theorem bodyStream (actual : a.L = L f a.W facts) (v : Chosen G a.P r.mothers q) :
    ∃ w, (∀ i, Spells a (G.col q i) (G.col w i)) ∧
      ∀ i, a.D.Lt (G.col w (G.succ i)) (G.col w i) := by
  obtain ⟨w,t⟩ := G.of_bits (P:=fun i j => ∃ z, Spells a (G.col q i) z ∧ M.lower j z)
    (fun i j => exR fun _ k _ z => ((G.col_def (Real.const q) (num (k.num i))).binary
      (real z) (spellLow a)).and (Simple.mem (k.num j) z))
  have s (i) : Spells a (G.col q i) (G.col w i) := by
    obtain ⟨z,h,e⟩ := total (v.1.1 i)
    have eq : G.col w i = z := by
      refine M.real_ext fun j => (t i j).trans ⟨?_,fun l => ⟨z,h,l⟩⟩
      rintro ⟨y,g,b⟩
      rwa [e y g] at b
    rwa [eq]
  exact ⟨w,s,fun i => (compare actual (v.1.1 _) (v.1.1 _) (s _) (s i)).mp (v.1.2 i)⟩
end
end R5TRLater
