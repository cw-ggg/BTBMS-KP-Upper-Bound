import R5TRMixedPrior
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRMixed
open R5TRNeighbors
open R5TRLastWord (trunk)
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

open R5TRAssembly (Start Span)
open R5TRAssembly.Request (allSlots)
open R5TRClosed (physicalAddr record)
open R5TRClosedKeys (trunkLow countLow childLow)
open R5TRTerminal (Read Body Children selected good)
open R5TRPropagate (limit)
open R5TRSibling (Fork AtName dictionary)
open R5TRBooks (col domainAt)
variable {f} {facts : Facts M} {T : Start f facts} {ρ : Span T}
  {u v w e τ γ : M.R} {X : Type} {Γ : Ctx M X}
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q τ
local notation "H₀" => trunk R (f.p.stateAt s) a
local notation "B₀" => physicalAddr R a (root R a H₀ i)
local notation "D₀" => dictionary T.W f facts
local notation "mixed" => Pools.row (R5TRSibling.pool T) q

open R5TRJoined (Actual closed)
open R5TRBooks (graphAt)
open R5TRLastWord (Reads)
open R5TRSibling (firstKey)
variable {b₀ : M.R}

theorem oldWord (v : Chosen G T.P ρ.mothers q) (tok : G.edge (tokens T.W T.F) Q τ)
    (h : Alias T q τ x y) (k : (old T γ).has y) :
    ∃ w, Reads f T.D (firstKey f y) w ∧ R5TRRestore.Aligned R T.D (stamp G σ) x w := by
  have dom := k.1.1
  obtain ⟨st,_,m,t⟩ := (domainAt ..).mp dom
  obtain ⟨_,_,_,_,log,g⟩ := chartRegistered T.writes m t
  obtain ⟨w,r⟩ := R5TRLastWord.readExists T.D dom (program pr_skip R (col f y))
  exact ⟨_,r,restore v tok h st ⟨_,_,_,_,g,R5TRSibling.chain log⟩
    ((R5TRSibling.originalRead (a:=T) dom _).mpr r)⟩

theorem oldStrict (d : Actual T) (v : Chosen G T.P ρ.mothers q) (tok : G.edge (tokens T.W T.F) Q τ)
    (l : (group T q b₀).has x) (r : (group T q b₀).has y) (win : (keys T q).alphabet.lt x y)
    (sx : Alias T q τ x u) (sy : Alias T q τ y w) (hx : (old T γ).has u)
    (hy : (old T γ).has w) : (old T γ).lt u w := by
  obtain ⟨_,a,ax⟩ := oldWord v tok sx hx
  obtain ⟨_,b,ay⟩ := oldWord v tok sy hy
  obtain ⟨_,diff⟩ := win
  obtain ⟨_,_,h⟩ := R5TRRestore.wins (D:=T.D) (f:=f) l.1.1 ((same l).trans (same r).symm)
    diff (stamped T.W _) ax ay
  unfold firstKey at a b
  rw [←R5TRClosed.cursor (f:=f) (facts:=facts)] at a b
  unfold old Start.cmp
  rw [d.tail]
  exact (R5TRLastWord.onDomain facts T.writes hx.1.1 hy.1.1 (R5TRPropagate.event G G.zero false)).mpr
    ((R5TRLastWord.onReads facts a b).mpr ⟨_,h⟩)

def oldRead (d : Actual T) (v : Chosen G T.P ρ.mothers q) (tok : G.edge (tokens T.W T.F) Q τ)
    (past : ¬Current G b₀) (symbol : fourth G b₀ = oldSymbol G γ) (test : Earlier T q) :
    Read G (group T q b₀) (good G (old T γ)) where
  graph := R5TRBooks.graph G (aliasLow T q τ)
  total := by
    intro x h
    obtain ⟨_,_,_,_,hit⟩ := domain.mp h.1
    have e := (fourthAt (f:=f) x).symm.trans ((congrArg (fourth G) (same h)).trans symbol)
    rcases prior v τ hit (fun c => past ((same h) ▸ c)) with ⟨g,_⟩|⟨_,u,y,g,ali,p,l,r,lt⟩
    · exact (apart G _ _ (g.symm.trans e)).elim
    obtain rfl := (G.pair_eq (G.pair_eq (G.pair_eq (g.symm.trans e)).2).2).2
    exact ⟨u,paid d v test p l r lt,(graphAt G (aliasLow T q τ) _ _).mpr ali⟩
  strict := by
    intro x y u w l r diff a b g h
    exact oldStrict d v tok l r diff ((graphAt G (aliasLow T q τ) _ _).mp g)
      ((graphAt G (aliasLow T q τ) _ _).mp h) a.1 b.1

/-- Only supplying logs with a genuine closed child need this selection. -/
def Roots (T : Start f facts) (q : M.R) := ∀ s a i x p, Occurs T q x p s a i →
    Closed f s (R5TRClosedKeys.child R (f.p.stateAt s) a i) →
    R5TRClosedSelect.Seeded T (mother G s a p)

theorem rootsOfSeeded (h : ∀ i, R5TRClosedSelect.Seeded T (G.col (G.col q i) G.zero)) : Roots T q := by
  rintro _ _ _ _ _ ⟨z,e,_⟩ _
  exact e ▸ h z

def Project (T : Start f facts) (q x y : M.R) := Site T q x (R5TRJoined.root G y)

theorem projectLow (T : Start f facts) (q : M.R) :
    Binary (M:=M) (Project T q) := by
  unfold Project
  intro _ _ _ _ x y
  exact (real x).binary ((G.col_def (G.col_def (real y) (Local.Num.const G.zero))
    (Local.Num.const G.zero)).pair G (Real.const _)) (sitesLow T q)

/-- Only the closed children which really occur are tested. -/
def PaidClosed (T : Start f facts) (q : M.R) := ∀ s a i x p, Occurs T q x p s a i →
    let b := R5TRClosedKeys.child R (f.p.stateAt s) a i
    Closed f s b → GoodAt G (closed f) (pad G (record G s b))

theorem paidOfRoots (seed : Roots T q) : PaidClosed T q :=
  fun _ _ _ _ _ hit cl => closedPaid hit cl (seed _ _ _ _ _ hit cl)

def cleared (v : Chosen G T.P ρ.mothers q) (tok : G.edge (tokens T.W T.F) Q τ)
    (past : ¬Current G b₀) (symbol : fourth G b₀ = stop G) (seed : PaidClosed T q) :
    Read G (group T q b₀) (good G (closed f)) where
  graph := R5TRBooks.graph G (projectLow T q)
  total := by
    intro x h
    obtain ⟨s,a,i,p,hit⟩ := domain.mp h.1
    have e := (fourthAt (f:=f) x).symm.trans ((congrArg (fourth G) (same h)).trans symbol)
    rcases prior v τ hit (fun c => past ((same h) ▸ c)) with ⟨_,cl⟩|⟨_,_,_,g,_⟩
    · refine ⟨_,seed _ _ _ _ _ hit cl,(graphAt G (projectLow T q) _ _).mpr
        ⟨_,_,_,_,hit,?_⟩⟩
      exact R5TRJoined.rootAt (R5TRBooks.sides G _ _).1
    exact (apart G _ _ (e.symm.trans g)).elim
  strict := by
    intro x y u w l r diff a b g h
    exact closedStrict v tok l r diff ((graphAt G (projectLow T q) _ _).mp g)
      ((graphAt G (projectLow T q) _ _).mp h) a.1.1 b.1.1

theorem source (d : Actual T) (v : Chosen G T.P ρ.mothers q) (tok : G.edge (tokens T.W T.F) Q τ)
    (seed : PaidClosed T q) (test : Earlier T q) (b : M.R) :
    Nonempty (Read G (group T q b) (mixed)) ∨
      ∃ D : Axis M, D.Defined ∧ Nonempty (Read G (group T q b) (good G D)) := by
  by_cases cur : Current G b
  · exact .inl ⟨fresh v tok cur⟩
  by_cases any : ∃ x, (group T q b).has x
  · obtain ⟨x,h⟩ := any
    obtain ⟨_,_,_,_,hit⟩ := domain.mp h.1
    have e := (congrArg (fourth G) (same h)).symm.trans (fourthAt (f:=f) x)
    rcases prior v τ hit (fun c => cur ((same h) ▸ c)) with ⟨g,_⟩|⟨γ,_,_,g,_⟩
    · exact .inr ⟨_,R5TRJoined.defined f,⟨cleared v tok cur (e.trans g) seed⟩⟩
    exact .inr ⟨_,poolDefined T.w _ _ γ,⟨oldRead d v tok cur (e.trans g) test⟩⟩
  exact .inl ⟨T.H,fun x h => (any ⟨x,h⟩).elim,fun x _ _ _ h => (any ⟨x,h⟩).elim⟩
end
end R5TRMixed
