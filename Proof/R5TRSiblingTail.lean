import R5TRSibling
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
local notation "Q" => allSlots G q
local notation "σ" => G.pair Q tok
local notation "B" => Pools.row (pool a) q
local notation "O" => Pools.row (Request.pool a) q

theorem trans (hx : (B).has x) (hy : (B).has y) (hz : (B).has z) (l : (B).lt x y) (k : (B).lt y z) :
    (B).lt x z := by
  obtain ⟨p,u,_⟩ := uniqueRead hx (program pr_skip R (col f x))
  obtain ⟨b,w,_⟩ := uniqueRead hy (program pr_skip R (col f y))
  obtain ⟨c,v,_⟩ := uniqueRead hz (program pr_skip R (col f z))
  exact (comparison u v).mpr (R5TRLastWord.trans u w v ((comparison u w).mp l) ((comparison w v).mp k))

theorem descent (h : Stream G (B).has (B).lt z) (lt : i < j) : (B).lt (G.col z j) (G.col z i) := by
  have low : Binary (M:=M) (B).lt := ((pool a).input.defined a.H q).lt
  have test : Simple (numCtx M) (fun n => i < n → (B).lt (G.col z n) (G.col z i)) := by
    simp only [←R.less]
    have t := num (numId M)
    exact ((Local.Num.const _).lt t).imp ((G.col_def (Real.const _) t).binary (Real.const _) low)
  refine G.induction test ?_ ?_ j lt
  · rw [Ground.zero,f.p.zero,R.z]; exact fun l => ((R.M.zero _).not_gt l).elim
  intro n ih l
  rw [Ground.succ,f.p.succ,R.s] at l
  rcases (R.M.lt_next_iff.mp l).eq_or_lt with e|e
  · subst n; exact h.2 _
  exact trans (h.1 _) (h.1 _) (h.1 _) (h.2 _) (ih e)

/-- Any good old pool meets a descending mixed sequence only in a bounded set of indices. -/
theorem forced (actual : a.L = L f a.W facts) (sign : G.edge (tokens a.W a.F) Q tok)
    (h : Stream G (B).has (B).lt z) (old : ¬(Request.pool a).bad q) :
    ∃ i, ∀ j, i < j → Extended a σ (G.col (G.col z j) G.zero) := by
  by_cases any : ∃ i, (O).has (G.col z i)
  · obtain ⟨i,hit⟩ := any
    obtain ⟨F,v⟩ := unary_family G.low (P:=fun x => ∃ i, G.col z i = x)
      (fun x => exN fun _ r _ n => (G.col_def (Real.const _) (num n)).eq (real (r.real x)))
    obtain ⟨y,m,e,least⟩ := R5TRTerminal.wf_of_good a.w ((Request.pool a).input.defined a.H q) old F
      ⟨_,hit,(v _).mpr ⟨_,rfl⟩⟩
    obtain ⟨k,rfl⟩ := (v y).mp e
    refine ⟨k,fun j l => ?_⟩
    rcases (member sign).mp (h.1 j) with o|n
    · exact (least _ o ((oldCompare actual sign o m).mp (descent h l)) ((v _).mpr ⟨_,rfl⟩)).elim
    exact n.2
  exact ⟨G.zero,fun j _ => ((member sign).mp (h.1 j) |>.resolve_left (fun w => any ⟨j,w⟩)).2⟩

/-- A choice of padding outside a fork prefix cannot change the spelling. -/
theorem forkData (a : Start f facts) (reg : Registered f p) (h : Fork f α p x) (g : Fork f α p y) :
    (dictionary a.W f facts).data x = (dictionary a.W f facts).data y := by
  have eq {k z} : AtName f x k z ↔ AtName f y k z := (inherited reg h).trans (inherited reg g).symm
  refine (readOne a.W f facts y).unique ?_ (readAll _ _ _ _)
  intro i
  simpa only [Look,eq] using readAll a.W f facts x i

/-- A slot of the stream with the specified mother and physical child number. -/
def Uses (f : Frame path R) (α q z : M.R) (i l n : M.N) :=
  let p := G.col (G.col q i) G.zero
  let y := G.col (G.col z n) G.zero
  Fork f α p y ∧ ∃ s u d, y = mother G s u d ∧ R.right u = l

theorem useLow (f : Frame path R) (α q z : M.R) {i l n : X → M.N}
    (a : Local.Num Γ i) (b : Local.Num Γ l) (c : Local.Num Γ n) :
    Simple Γ (fun w => Uses f α q z (i w) (l w) (n w)) := by
  have p := G.col_def (G.col_def (Real.const q) a) (Local.Num.const G.zero)
  have y := G.col_def (G.col_def (Real.const z) c) (Local.Num.const G.zero)
  refine (forkLow f (Real.const α) p y).and (exN ?_)
  intro _ _ _ r _ s
  refine exN ?_
  intro _ _ _ t _ u
  refine exR ?_
  intro _ _ _ v _ d
  have H := t.trans v
  have K := r.trans H
  have U := num (v.num u)
  exact ((y.comp K).eq (motherLow G (num (H.num s)) U (real d))).and
    ((appLow (R:=R) Raw.PR.id.right U).eq (b.comp K))

theorem geometry (g : Fork f α (mother G s b d) (mother G i u e)) :
    i = s ∧ R.left u = R.left b ∧ R.right u < untilAt R (levelAt R (f.p.stateAt s) b)
      (R.right b) (R5TRSplit.parentAt R (levelAt R (f.p.stateAt s) b) (R.right b)) := by
  obtain ⟨_,_,_,_,_,_,w,h,_,_,_,_,_,_,_,_,l,_,t,_⟩ := g
  obtain ⟨rfl,rfl,rfl⟩ := motherInj w
  obtain ⟨rfl,rfl,rfl⟩ := motherInj h
  exact ⟨rfl,l,t⟩

theorem once (v : Chosen G a.P r.mothers q) (h : Stream G (B).has (B).lt z)
    {m n : M.N} (lt : m < n) (u : Uses f σ q z i l m) (w : Uses f σ q z i l n) : False := by
  obtain ⟨p,_,_,_,b,t⟩ := u
  obtain ⟨p',_,_,_,b',t'⟩ := w
  obtain ⟨_,_,_,e,_⟩ := R5TRBooks.source f ((domainAt ..).mp (r.sound.source _ (v.1.1 i).1.1)).1
  have reg := ((domainAt ..).mp (r.sound.source _ (v.1.1 i).1.1)).2
  obtain ⟨_,hb,hg⟩ := reg
  have same := forkData a (chartRegistered a.writes hb hg) p p'
  rw [e,aliasMother,b] at p
  rw [e,aliasMother,b'] at p'
  obtain ⟨rfl,l₁,_⟩ := geometry p
  obtain ⟨rfl,l₂,_⟩ := geometry p'
  have idAddr {x y : M.N} (a : R.left x = R.left y) (b : R.right x = R.right y) : x = y := by
    rw [←R.pair_unpair x,a,b,R.pair_unpair]
  obtain rfl := idAddr (l₁.trans l₂.symm) (t.trans t'.symm)
  obtain ⟨_,_,_,g,c⟩ := R5TRBooks.source f (sourced (h.1 m))
  obtain ⟨_,_,_,g',c'⟩ := R5TRBooks.source f (sourced (h.1 n))
  rw [g,aliasMother] at b
  rw [g',aliasMother] at b'
  obtain ⟨rfl,rfl,rfl⟩ := motherInj b
  obtain ⟨rfl,rfl,rfl⟩ := motherInj b'
  have eq := R.succ_injective (c.symm.trans c')
  obtain ⟨y,o,_⟩ := uniqueRead (h.1 m) (program pr_skip R (col f (G.col z m)))
  have t : Reads f (dictionary a.W f facts) (firstKey f (G.col z n)) y := by
    rw [g,aliasMother,g',aliasMother] at same
    apply (onSource g' c').mpr
    have got := (onSource g c).mp o
    unfold Frozen.Whole Frozen.letter at got ⊢
    rwa [eq,same] at got
  exact R5TRLastWord.irr t ((comparison t o).mp (descent h lt))

omit [LinearOrder M.N] [Zero M.N] in
theorem avoid (G : Ground M) {P : M.N → M.N → Prop}
    (low : ∀ {X : Type} {Γ : Ctx M X} {i j}, Local.Num Γ i → Local.Num Γ j →
      Simple Γ (fun w => P (i w) (j w)))
    (each : ∀ i, ∃ k, ∀ j, M.pred lessIndex k j → ¬ P i j) :
    ∀ b, ∃ k, ∀ j, M.pred lessIndex k j → ∀ i, M.pred lessIndex i b → ¬ P i j := by
  have test : Simple (numCtx M) (fun b => ∃ k, ∀ j, M.pred lessIndex k j →
      ∀ i, M.pred lessIndex i b → ¬ P i j) := by
    refine exN ?_
    intro _ _ _ h _ k
    refine allN ?_
    intro _ _ _ v _ j
    refine ((num (v.num k)).lt (num j)).imp (allN ?_)
    intro _ _ _ w _ i
    exact ((num i).lt (num ((h.trans (v.trans w)).num (numId M)))).imp (low (num i) (num (w.num j))).neg
  refine G.induction test ⟨G.zero,fun _ _ _ h => (G.ar.zero _ h).elim⟩ ?_
  rintro b ⟨k,h⟩
  obtain ⟨l,v⟩ := each b
  have bound : ∃ n, ∀ j, M.pred lessIndex n j → M.pred lessIndex k j ∧ M.pred lessIndex l j := by
    rcases Words.triN G k l with s|rfl|s
    · exact ⟨l,fun _ t => ⟨G.ar.linear.trans _ _ _ s t,t⟩⟩
    · exact ⟨k,fun _ t => ⟨t,t⟩⟩
    exact ⟨k,fun _ t => ⟨t,G.ar.linear.trans _ _ _ s t⟩⟩
  obtain ⟨n,w⟩ := bound
  refine ⟨n,fun j t i r => ?_⟩
  rcases Words.beforeNext G r with e|rfl
  · exact h j (w _ t).1 i e
  exact v j (w _ t).2

theorem leave (v : Chosen G a.P r.mothers q) (h : Stream G (B).has (B).lt z) (tok : M.R) :
    ∀ bound, ∃ k, ∀ n, k < n → ∀ i, i < bound → ¬ ∃ l, Uses f (G.pair Q tok) q z i l n := by
  simp only [←R.less]
  refine avoid G (fun i n => exN fun _ h _ l => useLow f _ _ _ (i.comp h) (num l) (n.comp h)) ?_
  intro i
  have finite (l) : ∃ k, ∀ n, M.pred lessIndex k n → ¬Uses f (G.pair Q tok) q z i l n := by
    by_cases any : ∃ j, Uses f (G.pair Q tok) q z i l j
    · obtain ⟨j,w⟩ := any
      exact ⟨j,fun _ t => once v h (by rwa [R.less] at t) w⟩
    exact ⟨G.zero,fun n _ w => any ⟨n,w⟩⟩
  obtain ⟨s,b,d,e,_⟩ := R5TRBooks.source f ((domainAt ..).mp (r.sound.source _ (v.1.1 i).1.1)).1
  let H := levelAt R (f.p.stateAt s) b
  let N := untilAt R H (R.right b) (R5TRSplit.parentAt R H (R.right b))
  obtain ⟨k,g⟩ := avoid G (fun l n => useLow f _ _ _ (Local.Num.const _) l n) finite N
  refine ⟨k,?_⟩
  rintro j t ⟨l,w⟩
  obtain ⟨p,_,_,_,m,rfl⟩ := id w
  rw [e,aliasMother,m] at p
  exact g j t _ (by rw [R.less]; exact (geometry p).2.2) w

/-- If the old request is good, every descending mixed stream eventually
uses only direct siblings from beyond any prescribed internal prefix. -/
theorem escape (actual : a.L = L f a.W facts) (v : Chosen G a.P r.mothers q)
    (sign : G.edge (tokens a.W a.F) Q tok) (h : Stream G (B).has (B).lt z)
    (old : ¬(Request.pool a).bad q) (bound : M.N) :
    ∃ k, ∀ n, k < n → Extended a σ (G.col (G.col z n) G.zero) ∧
      (∃ i l, Uses f σ q z i l n) ∧ ∀ i l, Uses f σ q z i l n → bound ≤ i := by
  obtain ⟨k,g⟩ := forced actual sign h old
  obtain ⟨l,w⟩ := leave v h tok bound
  refine ⟨max k l,fun n h => ?_⟩
  obtain ⟨t,u⟩ := max_lt_iff.mp h
  have extra := g n t
  obtain ⟨i,_,_,_,_,_,e,y,p,_⟩ := recover extra
  exact ⟨extra,⟨i,_,by rw [←e] at p; exact ⟨p,_,_,_,y,rfl⟩⟩,
    fun i l x => le_of_not_gt (fun s => w _ u _ s ⟨l,x⟩)⟩

def Bounded (f : Frame path R) (q : M.R) := ∃ bound, ∀ i, bound ≤ i → ∀ s b d,
    G.col (G.col q i) G.zero = mother G s b d →
    let H := levelAt R (f.p.stateAt s) b
    let t := untilAt R H (R.right b) (R5TRSplit.parentAt R H (R.right b))
    ∀ j, R.right b < j → j < t → ¬Link R (f.p.stateAt s) (R.pair (R.left b) j) b

/-- With only boundedly many affected mothers, the original propagation
can be used verbatim, even if the block decomposition uses the larger pool. -/
theorem equivalent (actual : a.L = L f a.W facts) (v : Chosen G a.P r.mothers q)
    (small : Bounded f q) : (pool a).bad q ↔ (Request.pool a).bad q := by
  obtain ⟨tok,t,_⟩ := r.token v
  constructor
  · rintro ⟨z,h⟩
    by_contra old
    obtain ⟨b,g⟩ := small
    obtain ⟨k,w⟩ := escape actual v t h old b
    obtain ⟨e,_,l⟩ := w _ (R.M.lt_next k)
    obtain ⟨i,s,c,d,u,_,mom,eq,p,left,lt,bnd,link⟩ := recover e
    rw [←mom] at p
    have hi := l i (R.right u) ⟨p,_,_,_,eq,rfl⟩
    apply g i hi s c d mom _ lt bnd
    rwa [←left,R.pair_unpair]
  rintro ⟨z,h⟩
  exact ⟨z,fun i => (member t).mpr (.inl (h.1 i)),fun i =>
    (oldCompare actual t (h.1 _) (h.1 _)).mpr (h.2 i)⟩

theorem readback (actual : a.L = L f a.W facts) (v : Chosen G a.P r.mothers q)
    (small : Bounded f q) (body : R5TRTerminal.Body G (R5TRTerminal.selected G r.mothers q) (B)) :
    (Request.pool a).bad q := by
  have low : r.mothers.Defined := by
    rw [Span.mothers,←Page.rowAt r.sound]; exact R5TRTerminal.Initial.defined _ _ _
  exact (equivalent actual v small).mp
    (R5TRTerminal.readback a.w low ((pool a).input.defined a.H q) v.1 body)
end
end R5TRSibling
