import R5TRSiblingBoundCut
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRSiblingBound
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
open R5TRSibling R5TRLastWord
open OmegaY.PTO.Gap.SetTree (Term)
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q tok
local notation "B" => Pools.row (R5TRSibling.pool a) q
local notation "O" => Pools.row (Request.pool a) q
local notation "D" => dictionary a.W f facts
variable {w : M.R}

/-- A late physical fork. The common token is fixed throughout the test. -/
def Issued (a : Start f facts) (q tok : M.R) (i : M.N) (x : M.R) :=
  ((pool a).row q).has x ∧ Fork f (G.pair (allSlots G q) tok)
    (G.col (G.col q i) G.zero) (G.col x G.zero)

theorem physical (h : Issued a q tok i x) :
    ∃ s b d u e, G.col (G.col q i) G.zero = mother G s b d ∧ G.col x G.zero = mother G s u e ∧
      R.left u = R.left b ∧ R.right b < R.right u ∧
      R.right u < untilAt R (levelAt R (f.p.stateAt s) b) (R.right b)
        (R5TRSplit.parentAt R (levelAt R (f.p.stateAt s) b) (R.right b)) ∧
      Link R (f.p.stateAt s) u b ∧
      R5TRPrice.cost f x < R5TRPrice.cost f (G.col q i) := by
  obtain ⟨_,_,_,_,_,_,src,dst,_,_,st,_,_,_,_,_,p,l,bnd,link⟩ := h.2
  refine ⟨_,_,_,_,_,src,dst,p,l,bnd,link,?_⟩
  rw [R5TRPrice.costAt f src,R5TRPrice.costAt f dst]
  exact R5TRPrice.step facts st

/-- The old witness can depend on the requested prefix. It may come from
any selected mother, and need not be a surrogate for a particular child. -/
def Reflects (a : Start f facts) (q tok : M.R) := ∀ w, Branch a q tok w →
  (∀ b d, ∃ i x, b ≤ i ∧ Issued a q tok i x ∧ Near a w x d) →
  ∀ n, ∃ y, ((Request.pool a).row q).has y ∧ Near a w y n

theorem later (actual : R5TRJoined.Actual a) (v : Chosen G a.P r.mothers q)
    (sign : G.edge (tokens a.W a.F) Q tok) (h : Stream G (B).has (B).lt z)
    (old : ¬(Request.pool a).bad q) :
    ∃ w, Branch a q tok w ∧ ∀ b d, ∃ k, ∀ n, k < n →
      (∃ i, b ≤ i ∧ Issued a q tok i (G.col z n)) ∧ Near a w (G.col z n) d := by
  obtain ⟨w,hw,lim⟩ := converge sign h
  refine ⟨w,hw,fun b d => ?_⟩
  obtain ⟨k,t⟩ := escape actual.tail v sign h old b
  obtain ⟨l,r⟩ := lim d
  refine ⟨max k l,fun n u => ?_⟩
  obtain ⟨e,g⟩ := max_lt_iff.mp u
  obtain ⟨_,⟨i,j,y⟩,hi⟩ := t n e
  exact ⟨⟨i,hi _ _ y,h.1 n,y.1⟩,r _ g⟩

theorem ofReflects (actual : R5TRJoined.Actual a) (v : Chosen G a.P r.mothers q)
    (sign : G.edge (tokens a.W a.F) Q tok) (cover : Reflects a q tok)
    (bad : (pool a).bad q) : (Request.pool a).bad q := by
  by_contra old
  obtain ⟨z,h⟩ := bad
  obtain ⟨w,hw,lim⟩ := later actual v sign h old
  obtain ⟨d,no⟩ := oldThin actual sign old w
  obtain ⟨y,u,p⟩ := cover w hw (fun b t => by
    obtain ⟨k,g⟩ := lim b t
    obtain ⟨⟨i,l,r⟩,s⟩ := g _ (R.M.lt_next k)
    exact ⟨i,_,l,r,s⟩) d
  exact no _ u p

/-- Both previous tests suffice, with a common token. -/
theorem prior (actual : R5TRJoined.Actual a) (v : Chosen G a.P r.mothers q)
    (cover : Bounded f q ∨ ∃ b, Nonempty (Proxies r q tok b)) : Reflects a q tok := by
  intro w _ late
  exfalso
  rcases cover with ⟨b,empty⟩|⟨b,⟨e⟩⟩
  · obtain ⟨i,x,hi,h,_⟩ := late b G.zero
    obtain ⟨s,c,d,u,_,mom,_,left,l,t,link,_⟩ := physical h
    apply empty i hi s c d mom _ l t
    rwa [←left,R.pair_unpair]
  have wf := (e.read actual.tail actual.price v).wf (R5TRSibling.defined a q tok b)
    (R5TRTerminal.goodWF a.w (rowDefined r))
  obtain ⟨n,h⟩ := thin (a:=a) (q:=q) (C:=LateChild a q tok b) wf (fun _ _ _ _ l => l) w
  obtain ⟨i,x,hi,hx,m⟩ := late b n
  exact h _ ⟨hx.1,i,hi,hx.2⟩ m

/-- A strict upper approximant has physical tape length strictly beyond
the agreement bound. The initial common opening and stamp are included. -/
theorem long (h : Near a w x b) (src : x = name G s u (limit R (col f x)) e)
    (colAt : program pr_column R (R.pair (f.p.stateAt s) u) = R.S (col f x)) :
    b < R5TRSplit.len R (block f s u (col f x) (program pr_skip R (col f x))) := by
  obtain ⟨p,r,⟨j,l⟩,t⟩ := h
  have endAt := R5TRNeighbors.beforeEnd facts f ((onSource src colAt).mp r) l
  refine lt_of_le_of_lt (le_of_not_gt fun k => ?_) endAt
  have eq := t j (by rwa [R.less])
  exact (D).alphabetPaid.order.irrefl _ (mem r j) (eq ▸ l.2)

/-- The physical length uses the first cut and the whole following trunk. -/
def lengthAt (f : Frame path R) (s u c : M.N) :=
  R5TRSplit.len R (block f s u c (program pr_skip R c))

def Short (f : Frame path R) (q : M.R) := ∃ b L, ∀ i, b ≤ i → ∀ s a d u c,
  G.col (G.col q i) G.zero = mother G s a d → R.left u = R.left a → R.right a < R.right u →
  R.right u < untilAt R (levelAt R (f.p.stateAt s) a) (R.right a)
    (R5TRSplit.parentAt R (levelAt R (f.p.stateAt s) a) (R.right a)) →
  Link R (f.p.stateAt s) u a → program pr_column R (R.pair (f.p.stateAt s) u) = R.S c →
  lengthAt f s u c ≤ L

theorem ofShort (small : Short f q) : Reflects a q tok := by
  obtain ⟨b,L,h⟩ := small
  intro w _ late
  obtain ⟨i,x,hi,y,m⟩ := late b L
  obtain ⟨s,a,d,u,e,eq,dst,p,l,t,lk,_⟩ := physical y
  obtain ⟨_,_,_,src,r⟩ := R5TRBooks.source f (sourced y.1)
  rw [src,aliasMother] at dst
  obtain ⟨rfl,rfl,rfl⟩ := motherInj dst
  exact ((long m src r).not_ge (h _ hi _ _ _ _ _ eq p l t lk r)).elim
end
end R5TRSiblingBound
