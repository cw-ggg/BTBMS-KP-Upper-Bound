import R5TRSiblingNames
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
open R5TRLater (outside)
open R5TRLater.Proposal (Extra extraLow)
variable (f : Frame path R)

/-- Exactly one terminal extension. Its parent must separately be certified in the old chart. -/
def Fork (α p y : M.R) := ∃ s L D A E B,
  let a := R.M.atIndex D L
  let b := R.M.atIndex E (R.M.S L)
  p = mother G s a (data G L D A) ∧ y = mother G s b (data G (R.M.S L) E B) ∧
  Prefix R G L E D B A ∧ G.col B L = stamp G α ∧ Step f s a b ∧ Extra f s a b (data G L D A) α

theorem forkLow {X : Type} {Γ : Ctx M X} {α p y : X → M.R}
    (t : Real Γ α) (u : Real Γ p) (v : Real Γ y) :
    Simple Γ (fun w => Fork f (α w) (p w) (y w)) := by
  unfold Fork
  simp only [←R.s,←f.p.succ]
  refine exN ?_
  intro _ _ _ r _ s
  refine exN ?_
  intro _ _ _ j _ n
  refine exN ?_
  intro _ _ _ k _ d
  refine exR ?_
  intro _ _ _ w _ x
  refine exN ?_
  intro _ _ _ l _ e
  refine exR ?_
  intro _ _ _ z _ b
  have i := l.trans z
  have h := w.trans i
  have c := k.trans h
  have o := j.trans c
  have q := r.trans o
  have s' := num (o.num s)
  have L := num (c.num n)
  have D := num (h.num d)
  have A := real (i.real x)
  have E := num (z.num e)
  have B := real b
  have a' := idxLow f D L
  have b' := idxLow f E (L.next G)
  have d' := dataLow G L D A
  exact ((u.comp q).eq (motherLow G s' a' d')).and (((v.comp q).eq
    (motherLow G s' b' (dataLow G (L.next G) E B))).and ((prefixLow f L E D B A).and
    (((G.col_def B L).eq ((Real.const _).pair G (t.comp q))).and ((stepLow f s' a' b').and
    (extraLow f s' a' b' d' (t.comp q))))))

variable {f}
variable (a : Start f facts)

def Extended (α y : M.R) := ∃ p β, Past a.W a.F p β ∧
    (axis a.W).lt β (stamp G α) ∧ Fork f α p y

theorem extendedLow : Binary (M:=M) (Extended a) := by
  intro _ _ _ _ t y
  refine exR ?_
  intro _ _ _ i _ p
  refine exR ?_
  intro _ _ _ j _ z
  have h := i.trans j
  have u := real (h.real t)
  have b := real (j.real p)
  exact (pastLow _ _ b (real z)).and (((real z).binary ((Real.const _).pair G u)
    (axisPaid a.W).low.lt).and (forkLow f u b (real (h.real y))))

variable {a}

theorem notRegistered (facts : Facts M) (h : Fork f α p y) : ¬ Registered f y := by
  obtain ⟨s,L,D,A,E,B,_,rfl,pre,t,_,_,_,_,_,_,same,_⟩ := h
  intro g
  have log := unpack f ((table_iff f _).mpr g)
  obtain ⟨_,_,_,_,is⟩ := log.2 L (R.M.lt_next _)
  rw [t] at is
  obtain ⟨_,_,_,_,_,_,_,_,_,_,inH⟩ := sentOfStamp f is
  exact outside facts ((pre.1 L le_rfl) ▸ same.symm) inH

theorem inherited (h : Registered f p) (g : Fork f α p y) :
    AtName f y k β ↔ Ref f p k β ∨
      ∃ s b d, p = mother G s b d ∧ k = R.S (program pr_number R b) ∧ β = stamp G α := by
  obtain ⟨s,L,D,A,E,B,rfl,rfl,pre,t,st,_⟩ := g
  have old := unpack f ((table_iff f _).mpr h)
  have new := (chain old).extend pre st
  constructor
  · rintro ⟨_,_,_,_,i,eq,_,lt,rfl,rfl⟩
    obtain ⟨rfl,_,v⟩ := motherInj eq
    obtain ⟨rfl,rfl,rfl⟩ := dataInj v
    rcases R.M.cleave lt with l|rfl
    · exact .inl ⟨_,_,_,_,i,rfl,old,l,by rw [pre.1 _ l.le],pre.2 i l⟩
    exact .inr ⟨_,_,_,rfl,by rw [pre.1 _ le_rfl],t⟩
  rintro (⟨_,_,_,_,i,eq,_,lt,rfl,rfl⟩|⟨_,_,_,eq,rfl,rfl⟩)
  · obtain ⟨rfl,_,v⟩ := motherInj eq
    obtain ⟨rfl,rfl,rfl⟩ := dataInj v
    exact ⟨_,_,_,_,i,rfl,new,lt.trans (R.M.lt_next _),by rw [pre.1 _ lt.le],(pre.2 i lt).symm⟩
  obtain ⟨rfl,rfl,rfl⟩ := motherInj eq
  exact ⟨_,_,_,_,L,rfl,new,R.M.lt_next _,by rw [pre.1 _ le_rfl],t⟩

local notation "Q" => allSlots G q
local notation "σ" => G.pair Q tok

theorem issue (a : Start f facts) (t : G.edge (tokens a.W a.F) Q tok)
    (eq : G.col (G.col q i) G.zero = mother G s b d)
    (extra : Extra f s b u d σ) (link : Link R (f.p.stateAt s) u b) :
    ∃ e, Extended a σ (mother G s u e) ∧ Fork f σ (mother G s b d) (mother G s u e) := by
  obtain ⟨β,⟨hb,w⟩,lt⟩ := ((tokenAt _ _ _ _).mp t).1 (G.pack i G.zero)
  rw [Request.motherAt,Ground.pack,G.ar.raw.left_pair,eq] at w
  obtain ⟨_,L,D,A,_,h⟩ := chartRegistered a.writes hb w
  obtain ⟨rfl,rfl,rfl⟩ := motherInj h
  obtain ⟨E,last,old⟩ := R.M.append D (R.M.S L) u
  obtain ⟨B,tag,labels⟩ := G.change A L (stamp G σ)
  have pre : Prefix R G L E D B A := ⟨fun _ h => (old _ (R.M.lt_next_iff.mpr h)).symm,
    fun _ h => (labels _ h.ne).symm⟩
  have fork : Fork f σ (mother G s (R.M.atIndex D L) (data G L D A))
      (mother G s u (data G (R.M.S L) E B)) :=
    ⟨_,_,_,_,_,_,rfl,by rw [last],pre,tag,by rw [last]; exact (step_iff f facts _ _ _).mpr link,
      by rwa [last]⟩
  exact ⟨_,⟨_,_,⟨hb,w⟩,lt,fork⟩,fork⟩

omit [LinearOrder M.N] [Zero M.N] in
/-- `allSlots` remembers the mothers even if the stream encoding is non-unique. -/
theorem sameMothers {q' : M.R} (h : allSlots G q = allSlots G q') (i : M.N) :
    G.col (G.col q i) G.zero = G.col (G.col q' i) G.zero := by
  have g := congrArg (fun z => Rows.mother G (G.col z (G.pack i G.zero))) h
  simp only [Request.motherAt,Ground.pack,G.ar.raw.left_pair] at g
  exact g

theorem recover (h : Extended a σ y) :
    ∃ i s b d u e, G.col (G.col q i) G.zero = mother G s b d ∧ y = mother G s u e ∧
      Fork f σ (mother G s b d) y ∧
      R.left u = R.left b ∧ R.right b < R.right u ∧
      R.right u < untilAt R (levelAt R (f.p.stateAt s) b) (R.right b)
        (R5TRSplit.parentAt R (levelAt R (f.p.stateAt s) b) (R.right b)) ∧
      Link R (f.p.stateAt s) u b := by
  obtain ⟨p,_,_,_,g⟩ := h
  obtain ⟨_,_,_,_,_,_,rfl,rfl,_,_,_,q',_,i,eq,mom,v⟩ := id g
  exact ⟨i,_,_,_,_,_,(sameMothers (G.pair_eq eq).1 i).trans mom,rfl,g,v⟩

theorem before (a : Start f facts) (parent : Past a.W a.F p β) (l : (axis a.W).lt β (stamp G α))
    (ref : Ref f p k z) : (axis a.W).has z ∧ (axis a.W).lt z (stamp G α) := by
  obtain ⟨s,n,D,A,j,rfl,_,lt,_,rfl⟩ := ref
  obtain ⟨h,e,_⟩ := sorted a.writes _ parent.1 _ _ _ _ parent.2 j lt
  exact ⟨h,e.elim (fun t => t.symm ▸ l)
    (fun t => (axisPaid a.W).order.trans _ _ _ h parent.1 (stamped a.W _) t l)⟩

end
end R5TRSibling
