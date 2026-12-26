import R5TRExtraOrder
import R5TRPropagate
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRExtraPropagate
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open R5TRSibling (AtName Chain dictionary)
open R5TRExtraOrder (Back)
open R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {F H C : M.F} {W : Window G} {q tok p b d t y x s : M.R} {i j k : M.N}
  {X : Type} {Γ : Ctx M X}

/-- 缺父位在零号，后继位按日志下标读实签。 -/
def Hist (G : Ground M) (p : M.R) (i : M.N) (b : M.R) :=
  (i = G.zero ∧ b = absent G) ∨ ∃ n, i = G.succ n ∧ b = G.col (G.col (G.col p G.one) G.one) n

omit [LinearOrder M.N] [Zero M.N] in
theorem histOne (G : Ground M) (p : M.R) (i : M.N) : ∃! b, Hist G p i b := by
  rcases G.ar.pred i with rfl|⟨n,rfl⟩
  · refine ⟨_,.inl ⟨rfl,rfl⟩,?_⟩
    rintro y (⟨_,rfl⟩|⟨j,e,_⟩)
    · rfl
    exact (G.ar.succ_ne _ e.symm).elim
  refine ⟨_,.inr ⟨n,rfl,rfl⟩,?_⟩
  rintro y (⟨e,_⟩|⟨j,e,rfl⟩)
  · exact (G.ar.succ_ne _ e).elim
  rw [G.ar.succ_inj e]

def history (G : Ground M) (p : M.R) (i : M.N) := (histOne G p i).choose

omit [LinearOrder M.N] [Zero M.N] in
theorem historyLow (G : Ground M) {p : X → M.R} {i : X → M.N} (u : Real Γ p) (v : Local.Num Γ i) :
    Real Γ (fun z => history G (p z) (i z)) := by
  constructor
  intro _ Δ π r y t
  have h : Simple Δ (fun z => Hist G (p (π z)) (i (π z)) (y z)) := by
    refine (((v.comp r).eq (Local.Num.const _)).and ((real t).eq (Real.const _))).or (exN ?_)
    intro _ _ _ l _ n
    exact ((v.comp (r.trans l)).eq ((num n).next G)).and ((real (l.real t)).eq
      (G.col_def (G.col_def (G.col_def (u.comp (r.trans l)) (Local.Num.const _))
        (Local.Num.const _)) (num n)))
  exact h.congr fun _ => ⟨fun a => (histOne _ _ _).unique (histOne _ _ _).choose_spec.1 a,
    fun e => e ▸ (histOne _ _ _).choose_spec.1⟩

/-- 全槽与普通签发共用物理链。只在耗尽时标缺父。 -/
def Tag (f : Frame path R) (x : M.R) (i : M.N) (b : M.R) :=
  (entry R (col f x) i = R.zero ∧ b = absent G) ∨
  ∃ k J, entry R (col f x) i = R.S (R.pair k J) ∧ AtName f (G.col x G.zero) k b

theorem tagLow (f : Frame path R) {x b : X → M.R} {i : X → M.N} (a : Real Γ x)
    (h : Local.Num Γ i) (z : Real Γ b) : Simple Γ (fun u => Tag f (x u) (i u) (b u)) := by
  have e := entryLow f a h
  refine ((e.eq (Local.Num.const _)).and (z.eq (Real.const _))).or (exN ?_)
  intro _ _ _ r _ k
  refine exN ?_
  intro _ _ _ u _ J
  have v := r.trans u
  have l := num (u.num k)
  rw [←f.p.succ,←f.p.pack]
  exact ((e.comp v).eq ((l.pair G (num J)).next G)).and
    (R5TRSibling.atLow f (G.col_def (a.comp v) (Local.Num.const _)) l (z.comp v))

theorem frozenTag (h : Tag f x i b) : ∃ n, history G (G.col x G.zero) n = b := by
  rcases h with ⟨_,rfl⟩|⟨_,_,_,u,L,D,A,n,e,_,_,_,rfl⟩
  · exact ⟨G.zero,(histOne _ _ _).unique (histOne _ _ _).choose_spec.1 (.inl ⟨rfl,rfl⟩)⟩
  refine ⟨G.succ n,(histOne _ _ _).unique (histOne _ _ _).choose_spec.1 (.inr ⟨n,rfl,?_⟩)⟩
  rw [e,mother,data,(sides G _ _).2,(sides G _ _).2]

theorem visible (facts : Facts M) (c : Back W F f) (h : M.upper x (domain W F f))
    (l : program pr_skip R (col f x) ≤ i) : ∃ b, (names W).has b ∧ Tag f x i b := by
  rcases R5TRTrack.view R (entry R (col f x) i) with e|⟨y,e⟩
  · exact ⟨_,.inl rfl,.inl ⟨e,rfl⟩⟩
  obtain ⟨z,t,hb,w⟩ := (domainAt ..).mp h
  have a := e.trans (congrArg R.S (R.pair_unpair y).symm)
  obtain ⟨b,r,v,_⟩ := c.visible facts z ⟨hb,w⟩ l a
  exact ⟨b,.inr v,.inr ⟨_,_,a,r⟩⟩

theorem skipLe (facts : Facts M) (f : Frame path R) (x s : M.R) (hs : (old G).has s) :
    program pr_skip R (col f x) ≤ pos f s x := by
  rw [←starts R facts]
  rcases R5TRPropagate.view G hs with rfl|⟨n,r,rfl⟩
  · rw [lastPos]; exact min_le_right _ _
  rw [finitePos]
  exact min_le_min (by rw [R.s]; exact (R.M.next _ _).mpr (R.M.lt_next_iff.mpr (by rw [R.z]; exact R.M.zero _))) le_rfl

theorem earlier (c : Back W F f) (u : G.edge (tokens W F) q tok)
    (e : G.col x G.zero = Register.mom G q j) (v : Tag f x i b) :
    (names W).lt b (stamp G (G.pair q tok)) := by
  rcases v with ⟨_,rfl⟩|⟨_,_,_,r⟩
  · exact .inl ⟨rfl,.inl (stamped W _)⟩
  obtain ⟨t,h,l⟩ := ((tokenAt W F _ _).mp u).1 j
  rw [←show G.col x G.zero = Rows.mother G (G.col q j) from e] at h
  exact .inr ⟨(c.bound h r).1,stamped W _,c.earlier h l r⟩
end
end R5TRExtraPropagate
