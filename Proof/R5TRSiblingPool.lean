import R5TRSiblingChosen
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
open OmegaY.PTO.Gap.SetTree (Term)

variable (a)
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q tok
local notation "D" => dictionary a.W f facts

def Member (q x : M.R) := ∃ tok, G.edge (tokens a.W a.F) (allSlots G q) tok ∧ Static f x ∧
    (G.edge a.F (stamp G (G.pair (allSlots G q) tok)) (G.col x G.zero) ∨
      Extended a (G.pair (allSlots G q) tok) (G.col x G.zero))

theorem memberLow : Binary (M:=M) (Member a) := by
  intro _ _ _ _ q x
  refine exR ?_
  intro _ _ _ h _ t
  have u := Request.low G (real (h.real q))
  have s := u.pair G (real t)
  have v := real (h.real x)
  have p := G.col_def v (Local.Num.const G.zero)
  exact (u.edge G (real t) (Term.const _)).and ((staticLow f v).and
    ((((Real.const _).pair G s).edge G p (Term.const _)).or (s.binary p (extendedLow a))))

abbrev firstKey (f : Frame path R) (x : M.R) := Table.key (G:=G) x (program pr_skip R (col f x))

theorem firstKeyLow (f : Frame path R) {x : X → M.R} (h : Real Γ x) :
    Real Γ (fun w => firstKey f (x w)) :=
  h.pair G ((appLow (R:=R) (program_pr pr_skip) (colLow f h)).numeral G)

def Compare (_ z : M.R) := R5TRLastWord.Earlier f D
  (firstKey f (G.col z G.zero)) (firstKey f (G.col z G.one))

theorem compareLow : Binary (M:=M) (Compare a) :=
  fun _ z => (firstKeyLow f (G.col_def (real z) (Local.Num.const G.zero))).binary
    (firstKeyLow f (G.col_def (real z) (Local.Num.const G.one))) (earlierLow f D)

def pool : Pools G := ⟨graph G (memberLow a),graph G (compareLow a)⟩

variable {a}
theorem member (sign : G.edge (tokens a.W a.F) Q tok) :
    ((pool a).row q).has x ↔ ((Request.pool a).row q).has x ∨
      Static f x ∧ Extended a σ (G.col x G.zero) := by
  rw [Request.poolAt,actualBottom facts a.writes _ sign]
  refine (graphAt G (memberLow a) q x).trans ?_
  constructor
  · rintro ⟨_,v,h,w⟩
    obtain rfl := uniqueToken _ _ sign v
    exact w.imp (fun b => ⟨h,b⟩) (fun b => ⟨h,b⟩)
  exact fun w => ⟨_,sign,w.elim (fun h => ⟨h.1,.inl h.2⟩) (fun h => ⟨h.1,.inr h.2⟩)⟩

theorem sourced (h : ((pool a).row q).has x) : Static f x := by
  obtain ⟨_,_,m,_⟩ := (graphAt G (memberLow a) _ _).mp h
  exact m

theorem uniqueRead (h : ((pool a).row q).has x) (j : M.N) :
    ∃! z, Reads f D (Table.key (G:=G) x j) z := by
  simpa only [readAt] using available D (sourced h) j

theorem comparison (r : Reads f D (firstKey f x) p) (t : Reads f D (firstKey f y) z) :
    ((pool a).row q).lt x y ↔ (dictionary a.W f facts).Lt p z := by
  refine (graphAt G (compareLow a) q (G.pair x y)).trans ?_
  rw [Compare,(sides G x y).1,(sides G x y).2]
  refine ⟨?_,fun w => ⟨_,_,r,t,w⟩⟩
  rintro ⟨_,_,b,c,w⟩
  rwa [R5TRLastWord.single b r,R5TRLastWord.single c t] at w

theorem originalRead (h : M.upper x (domain a.W a.F f)) (j : M.N) :
    Reads f D (Table.key (G:=G) x j) z ↔ Reads f a.D (Table.key (G:=G) x j) z := by
  obtain ⟨src,_,k,g⟩ := (domainAt ..).mp h
  obtain ⟨s,b,d,e,t⟩ := R5TRBooks.source f src
  rw [onSource e t,onSource e t]
  rw [e,aliasMother] at g
  unfold Frozen.Whole Frozen.letter Start.D
  rw [readOld facts a.W (chartRegistered a.writes k g)]

theorem oldCompare (actual : a.L = L f a.W facts) (sign : G.edge (tokens a.W a.F) Q tok)
    (h : ((Request.pool a).row q).has x) (k : ((Request.pool a).row q).has y) :
    ((pool a).row q).lt x y ↔ ((Request.pool a).row q).lt x y := by
  have dom {x} (u : ((Request.pool a).row q).has x) : M.upper x (domain a.W a.F f) := by
    rw [Request.poolAt,actualBottom facts a.writes _ sign] at u
    exact (domainAt ..).mpr ⟨u.1,_,stamped _ _,u.2⟩
  obtain ⟨p,l,_⟩ := uniqueRead ((member sign).mpr (.inl h)) (program pr_skip R (col f x))
  obtain ⟨z,w,_⟩ := uniqueRead ((member sign).mpr (.inl k)) (program pr_skip R (col f y))
  exact (comparison l w).trans (R5TRLater.bottomCompare actual sign h k
    ((originalRead (dom h) _).mp l) ((originalRead (dom k) _).mp w)).symm

theorem oldIff (sign : G.edge (tokens a.W a.F) Q tok) (h : ((pool a).row q).has x) :
    ((Request.pool a).row q).has x ↔ Registered f (G.col x G.zero) := by
  constructor
  · rw [Request.poolAt,actualBottom facts a.writes _ sign]
    exact fun g => chartRegistered a.writes (stamped _ _) g.2
  intro reg
  rcases (member sign).mp h with t|⟨_,_,_,_,_,fork⟩
  · exact t
  exact (notRegistered facts fork reg).elim

theorem selectedIssue (actual : a.L = L f a.W facts) (v : Chosen G a.P r.mothers q)
    (eq : G.col (G.col q i) G.zero = mother G s b d) :
    ∃ tok, G.edge (tokens a.W a.F) Q tok ∧
      let H := levelAt R (f.p.stateAt s) b
      let t := untilAt R H (R.right b) (R5TRSplit.parentAt R H (R.right b))
      ∀ j, R.right b < j → j < t →
        let u := R.pair (R.left b) j
        Link R (f.p.stateAt s) u b → ∃ e,
          let y := name G s u (limit R (R5TRSplit.readCol R H j)) e
          ((pool a).row q).has y ∧ ¬ ((Request.pool a).row q).has y ∧
          Fork f (G.pair Q tok) (mother G s b d) (G.col y G.zero) ∧
          R5TRPrice.cost f y < R5TRPrice.cost f (G.col q i) := by
  have hx : (R5TRTerminal.selected G r.mothers q).has (G.col q i) := ⟨v.1.1 _,i,rfl⟩
  obtain ⟨token,sign,test⟩ := R5TRLater.proposedCase (r:=r) (q:=q) actual v hx eq
  refine ⟨token,sign,?_⟩
  intro H t j l bnd u link
  obtain ⟨⟨extra,_⟩,no⟩ := test j l bnd link
  obtain ⟨e,ext,g⟩ := issue a sign eq extra link
  have atJ := (R5TRLater.selectedBody actual v hx eq).2 j (by rw [R.s]; exact (R.M.next _ _).mpr l) bnd
  refine ⟨e,(member sign).mpr (.inr ⟨⟨_,_,_,_,rfl,atJ.1⟩,?_⟩),no _ _,?_,?_⟩
  · rw [aliasMother]; exact ext
  · rw [aliasMother]; exact g
  rw [R5TRPrice.costAt f eq,R5TRPrice.costAt f (aliasMother G _ _ _ _)]
  exact R5TRPrice.step facts ((step_iff f facts _ _ _).mpr link)
end
end R5TRSibling
