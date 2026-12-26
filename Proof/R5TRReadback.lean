import R5TRReadbackRows
import R5TRReadbackOrigin

/-! Direct specialization to Frame.Physical. Only old tables, occurrence
comparisons and the three remaining transport/registration duties enter. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TRReadback
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment
noncomputable section
variable {M : Model} {G : Ground M}

/-- The older case can be supplied entirely by local comparisons against
chosen records. Repeated words need no tie comparison with one another. -/
theorem earlier {L : Letters G} {a : M.R} {P B : Axis M} {q : M.R}
    (d : P.Defined) (tr : Transitive P) (h : Chosen G B P q) (cmp : L.Preserves a P)
    (under : ∀ t, L.Used a t → P.has t ∧ ∃ i, P.lt t (G.col q i) ∧ B.lt t (G.col q i)) :
    L.Earlier a := by
  refine ⟨P,d,cmp,?_⟩
  intro t u
  obtain ⟨b,i,l,v⟩ := under t u
  exact good d tr h b l v

/-- A mother identifies a unique range position, including its whole frozen
history. The same time and address alone would be insufficient. -/
theorem sameIndex {T : Rows G} {q : M.R} (r : Presentation T q)
    {i j : M.N} (e : Rows.mother G (G.col q i) = Rows.mother G (G.col q j)) : i = j := by
  rcases Words.triN G i j with l|l|l
  · exact (r.2 i j l e).elim
  · exact l
  exact (r.2 j i l e.symm).elim

variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} {n : ℕ} {T : Rows G}
  {bottom : Pools G}

/-- The named token graph attaches its sign to the whole presentation. -/
def Issued (G : Ground M) (tokens : M.F) (q sign : M.R) :=
  ∃ tok, G.edge tokens q tok ∧ G.pair q tok = sign

omit [LinearOrder M.N] [Zero M.N] in
theorem issuedLow (tokens : M.F) : Binary (M:=M) (Issued G tokens) := by
  intro X Γ q sign a b
  exact exR fun _ k _ t => (G.edge_def (.const _) (k.real a) t).and
    (G.pair_def (k.real a) t (k.real b))

/-- The application must check routes and positions for all indicated
signs. A token on its own does not certify actual retention. -/
def physical (w : HasW G) (h : Layout f n T bottom) (target : Pools G)
    (routes : ∀ q tok, T.Request q → G.edge h.tokens q tok →
      Nonempty (R5TRClock.Route G (bottom.row q) (target.row (G.pair q tok))))
    (locate : ∀ q tok t, T.Request q → G.edge h.tokens q tok →
      (target.row (G.pair q tok)).has t → ∃ i, f.Hit (G.col q i) t)
    (entrance : ∀ α t, (target.row α).has t → f.Survives (Frame.grade G n) t) :
    f.Physical n T where
  bottom := bottom
  target := target
  retained := (binary_family G (issuedLow (G:=G) h.tokens)).choose
  sources := h.sources
  readback := readback w h
  late := by
    intro q r
    obtain ⟨tok,e,_⟩ := h.localData q ⟨r.1.1,r.2⟩
    exact ⟨G.pair q tok,(binary_family G (issuedLow (G:=G) h.tokens)).choose_spec _ _
      |>.mpr ⟨_,e,rfl⟩⟩
  routes := by
    intro q α r a
    obtain ⟨tok,e,rfl⟩ := ((binary_family G (issuedLow (G:=G) h.tokens)).choose_spec _ _).mp a
    exact routes _ _ r e
  locate := by
    intro q α t r a
    obtain ⟨tok,e,rfl⟩ := ((binary_family G (issuedLow (G:=G) h.tokens)).choose_spec _ _).mp a
    exact locate _ _ _ r e
  entrance := entrance

/-- Simultaneous production of the finite rows, sources, and readback
for a concrete selected family, given the individual slice constructions. -/
theorem supply (D : Frozen G) (f : Frame path R) (n : ℕ) (selected issued tokens : M.F)
    (facts : Facts M) (w : HasW G)
    (s : ∀ q, Presentation (D.rows f n selected) q → ∃ tok, G.edge tokens q tok ∧
      Nonempty (Slice f (D.rows f n selected) bottom issued q tok)) :
    (D.rows f n selected).FiniteRows ∧ f.Certified n (D.rows f n selected) ∧
    ∀ q, (D.rows f n selected).Request q → bottom.bad q :=
  ⟨D.finite f n selected facts,D.sources f n selected,
    readback w (f:=f) (n:=n) ⟨D.sources f n selected,issued,tokens,s⟩⟩

/-- The new colour minimum principle is a conclusion, before recursing
along any new colour. -/
theorem paid (facts : Facts M) (w : HasW G) (fin : T.FiniteRows) (h : Layout f n T bottom)
    (target : Pools G)
    (routes : ∀ q tok, T.Request q → G.edge h.tokens q tok →
      Nonempty (R5TRClock.Route G (bottom.row q) (target.row (G.pair q tok))))
    (locate : ∀ q tok t, T.Request q → G.edge h.tokens q tok →
      (target.row (G.pair q tok)).has t → ∃ i, f.Hit (G.col q i) t)
    (entrance : ∀ α t, (target.row α).has t → f.Survives (Frame.grade G n) t) :
    Paid T.colors :=
  pay w fin ((f.layer facts (physical w h target routes locate entrance)).receipt (falls path facts))
end
end R5TRReadback
