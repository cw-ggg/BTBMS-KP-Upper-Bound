import R5TRSiblingBoundBody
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

/-- The closed interval includes both endpoints, even aliases with equal spelling. -/
def Empty (a : Start f facts) (q x y : M.R) :=
  ∀ p, ((Request.pool a).row q).has p → ((pool a).row q).lt p y ∨ ((pool a).row q).lt x p

theorem mixedTri (hx : (B).has x) (hy : (B).has y) (l : ¬(B).lt x y) (hz : (B).has z)
    (t : (B).lt z y) : (B).lt z x := by
  obtain ⟨p,u,_⟩ := uniqueRead hx (program pr_skip R (col f x))
  obtain ⟨b,w,_⟩ := uniqueRead hy (program pr_skip R (col f y))
  obtain ⟨c,v,_⟩ := uniqueRead hz (program pr_skip R (col f z))
  apply (comparison v u).mpr
  have d := (comparison v w).mp t
  by_cases eq : p = b
  · rwa [eq]
  obtain ⟨i,h,ne⟩ := Words.first G eq
  rcases (D).alphabetPaid.order.tri _ _ (mem u i) (mem w i) with e|e|e
  · exact (l ((comparison u w).mpr ⟨_,h,e⟩)).elim
  · exact (ne e).elim
  exact R5TRLastWord.trans v w u d ⟨i,fun _ r => (h _ r).symm,e⟩

/-- Take the least old item overtaken anywhere on the mixed descent. -/
theorem gap (actual : R5TRJoined.Actual a) (sign : G.edge (tokens a.W a.F) Q tok)
    (h : Stream G (B).has (B).lt z) (old : ¬(Request.pool a).bad q) :
    ∃ k, ∀ i j, k < i → Empty a q (G.col z i) (G.col z j) := by
  have inc {p} (u : (O).has p) : (B).has p := (member sign).mpr (.inl u)
  have low : Binary (M:=M) (B).lt := ((R5TRSibling.pool a).input.defined a.H q).lt
  obtain ⟨F,e⟩ := unary_family G.low (P:=fun p => ∃ n, (B).lt (G.col z n) p)
    (fun p => exN fun _ d _ n => (G.col_def (Real.const _) (num n)).binary (real (d.real p)) low)
  by_cases some : ∃ p, (O).has p ∧ M.upper p F
  · obtain ⟨p,u,w,min⟩ := R5TRTerminal.wf_of_good a.w ((Request.pool a).input.defined a.H q) old F some
    obtain ⟨k,lt⟩ := (e p).mp w
    refine ⟨k,fun i j l y hy => or_iff_not_imp_left.mpr fun n => ?_⟩
    have step := h.2 j
    have mid := mixedTri (inc hy) (h.1 j) n (h.1 _) step
    have no : ¬(B).lt y p := fun t => min _ hy ((oldCompare actual.tail sign hy u).mp t)
      ((e _).mpr ⟨_,mid⟩)
    exact mixedTri (inc hy) (inc u) no (h.1 i) (R5TRSibling.trans (h.1 i) (h.1 k) (inc u) (descent h l) lt)
  exact ⟨G.zero,fun _ j _ y hy => or_iff_not_imp_left.mpr fun n => (some ⟨y,hy,
    (e _).mpr ⟨_,mixedTri (inc hy) (h.1 j) n (h.1 _) (h.2 j)⟩⟩).elim⟩

/-- A single model real codes all eventually constant prefixes. -/
theorem limitWord (h : Stream G (B).has (B).lt z) :
    ∃ w, (∀ j, (D).alphabet.has (G.col w j)) ∧
      ∀ d, ∃ k, ∀ n, k < n → ∀ p, Reads f D (firstKey f (G.col z n)) p → Words.same G w p d := by
  let L (p : M.R) := ∃ n, Reads f D (firstKey f (G.col z n)) p
  have low : Unary (M:=M) L := fun p => exN fun _ t _ n =>
    (firstKeyLow f (G.col_def (Real.const z) (num n))).binary (real (t.real p)) (readsLow f D)
  have sub : ∀ p, L p → ∀ i, (D).alphabet.has (G.col p i) := by
    rintro _ ⟨_,r⟩; exact mem r
  have paid := (D).alphabetPaid
  obtain ⟨y,g,_⟩ := uniqueRead (h.1 G.zero) (program pr_skip R (col f (G.col z G.zero)))
  have ne : ∃ p, L p := ⟨y,_,g⟩
  obtain ⟨w,u⟩ := collect G _ L paid low sub ne
  refine ⟨w,fun j => ?_,fun d => ?_⟩
  · obtain ⟨p,hp⟩ := Words.optimalExists G _ L paid low sub ne (G.succ j)
    rw [u p _ hp _ (G.ar.lt_succ _)]
    exact sub p hp.1 j
  obtain ⟨p,hp⟩ := Words.optimalExists G _ L paid low sub ne d
  obtain ⟨k,t⟩ := hp.1
  refine ⟨k,fun n l v r j b => ?_⟩
  obtain ⟨i,s,e⟩ := (comparison r t).mp (descent h l)
  rw [u p _ hp j b]
  apply Eq.symm
  apply s
  rcases Words.triN G j i with y|rfl|y
  · exact y
  · exact (hp.2 v ⟨_,r⟩ _ b ⟨s,e⟩).elim
  exact (hp.2 v ⟨_,r⟩ _ (G.ar.linear.trans _ _ _ y b) ⟨s,e⟩).elim

/-- The limit lies strictly below every actual word on the mixed descent. -/
theorem limitBelow (h : Stream G (B).has (B).lt z) {w : M.R}
    (stable : ∀ d, ∃ k, ∀ n, k < n → ∀ p, Reads f D (firstKey f (G.col z n)) p → Words.same G w p d)
    (n : M.N) (r : Reads f D (firstKey f (G.col z n)) p) : (D).Lt w p := by
  obtain ⟨v,s,_⟩ := uniqueRead (h.1 (G.succ n)) (program pr_skip R (col f (G.col z (G.succ n))))
  obtain ⟨i,e,g⟩ := (comparison s r).mp (h.2 n)
  obtain ⟨k,t⟩ := stable (G.succ i)
  let l := R.M.S (max k (G.succ n))
  obtain ⟨lk,ln⟩ := max_lt_iff.mp (R.M.lt_next (max k (G.succ n)))
  obtain ⟨u,b,_⟩ := uniqueRead (h.1 l) (program pr_skip R (col f (G.col z l)))
  have eq := t l lk _ b
  obtain ⟨j,hj,lj⟩ := (comparison b s).mp (descent h ln)
  rcases Words.triN G j i with a|rfl|a
  · have sm := G.ar.linear.trans _ _ _ a (G.ar.lt_succ _)
    exact ⟨j,fun d v => (eq d (G.ar.linear.trans _ _ _ v sm)).trans
      ((hj _ v).trans (e _ (G.ar.linear.trans _ _ _ v a))),by rw [eq _ sm,←e _ a]; exact lj⟩
  · refine ⟨j,fun d v => (eq d (G.ar.linear.trans _ _ _ v (G.ar.lt_succ _))).trans
      ((hj _ v).trans (e _ v)),?_⟩
    rw [eq _ (G.ar.lt_succ _)]
    exact (D).alphabetPaid.order.trans _ _ _ (mem b _) (mem s _) (mem r _) lj g
  exact ⟨i,fun d v => (eq d (G.ar.linear.trans _ _ _ v (G.ar.lt_succ _))).trans
    ((hj _ (G.ar.linear.trans _ _ _ v a)).trans (e _ v)),by rw [eq _ (G.ar.lt_succ _),hj _ a]; exact g⟩

/-- Approaching a branch from above. A longer common prefix than the
first difference to a fixed upper bound gives a strictly smaller item. -/
def Near (a : Start f facts) (w x : M.R) (b : M.N) :=
  ∃ p, Reads f (dictionary a.W f facts) (firstKey f x) p ∧
    (dictionary a.W f facts).Lt w p ∧ Words.same G w p b

theorem nearLow (a : Start f facts) (w : M.R) (b : M.N) : Unary (M:=M) (fun x => Near a w x b) := by
  intro _ _ _ x
  refine exR ?_
  intro _ _ _ r _ p
  exact ((firstKeyLow f (real (r.real x))).binary (real p) (readsLow f _)).and
    (((Real.const w).binary (real p) (Frozen.ltLow _)).and
     (Words.sameLow G (Real.const w) (real p) (Local.Num.const _)))

theorem closer {w : M.R} (u : Reads f D (firstKey f x) p)
    (l : Words.wins G (D).alphabet w p i) (h : Near a w y (G.succ i)) : (B).lt y x := by
  obtain ⟨v,r,_,s⟩ := h
  apply (comparison r u).mpr
  exact ⟨i,fun j t => (s j (G.ar.linear.trans _ _ _ t (G.ar.lt_succ _))).symm.trans (l.1 j t),
    by rw [←s i (G.ar.lt_succ _)]; exact l.2⟩

theorem retreat {w : M.R} (l : i ≤ j) (h : Near a w x j) : Near a w x i := by
  obtain ⟨p,r,t,s⟩ := h
  exact ⟨p,r,t,fun k b => s k (by rw [R.less] at b ⊢; exact b.trans_le l)⟩

/-- Every internally well-founded part has a neighbourhood free of strict
upper approximants. Only its ordering on actual occurrences is used. -/
theorem thin {C : Axis M} (wf : InternalWF M C.has C.lt)
    (cmp : ∀ x y, C.has x → C.has y → (B).lt x y → C.lt x y) (w : M.R) :
    ∃ b, ∀ x, C.has x → ¬ Near a w x b := by
  by_contra! h
  obtain ⟨F,e⟩ := unary_family G.low (P:=fun x => Near a w x G.zero) (nearLow a w G.zero)
  obtain ⟨x,g,u⟩ := h G.zero
  obtain ⟨y,t,r,min⟩ := wf F ⟨_,g,(e _).mpr u⟩
  obtain ⟨p,v,⟨i,l⟩,_⟩ := (e _).mp r
  obtain ⟨z,m,b⟩ := h (G.succ i)
  have zero : G.zero ≤ G.succ i := by rw [Ground.zero,f.p.zero,R.z]; exact R.M.zero _
  exact min z m (cmp _ _ m t (closer v l b)) ((e z).mpr (retreat zero b))

theorem oldThin (actual : R5TRJoined.Actual a) (sign : G.edge (tokens a.W a.F) Q tok)
    (old : ¬(Request.pool a).bad q) (w : M.R) : ∃ b, ∀ x, (O).has x → ¬ Near a w x b :=
  thin (q:=q) (C:=O) (R5TRTerminal.wf_of_good a.w ((Request.pool a).input.defined a.H q) old)
    (fun _ _ x y => (oldCompare actual.tail sign x y).mp) w

/-- The witness uses full physical tails and retains both common opening letters. -/
def Branch (a : Start f facts) (q tok w : M.R) :=
  (∀ j, (dictionary a.W f facts).alphabet.has (G.col w j)) ∧
  G.col w R.zero = embed G (stop G) ∧
  G.col w (R.S R.zero) = named G (stamp G (G.pair (allSlots G q) tok))

theorem converge (sign : G.edge (tokens a.W a.F) Q tok) (h : Stream G (B).has (B).lt z) :
    ∃ w, Branch a q tok w ∧ ∀ d, ∃ k, ∀ n, k < n → Near a w (G.col z n) d := by
  obtain ⟨w,m,t⟩ := limitWord h
  have close (d) : ∃ k, ∀ n, k < n → Near a w (G.col z n) d := by
    obtain ⟨k,u⟩ := t d
    refine ⟨k,fun n l => ?_⟩
    obtain ⟨p,r,_⟩ := uniqueRead (h.1 n) (program pr_skip R (col f (G.col z n)))
    exact ⟨p,r,limitBelow h t n r,u _ l _ r⟩
  obtain ⟨k,u⟩ := close (G.succ (R.S R.zero))
  obtain ⟨p,r,_,s⟩ := u _ (R.M.lt_next k)
  have lt : M.pred lessIndex R.zero (R.S R.zero) := by rw [R.less,R.s]; exact R.M.lt_next _
  exact ⟨w,⟨m,(s _ (G.ar.linear.trans _ _ _ lt (G.ar.lt_succ _))).trans (R5TRSibling.opening (a:=a) r),
    (s _ (G.ar.lt_succ _)).trans (headLetter sign (h.1 _) r)⟩,close⟩
end
end R5TRSiblingBound
