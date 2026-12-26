import R5TRSiblingBoundTime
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
variable {w : M.R} {st : Stage G} {v : Program.State a st}

theorem increasing {A P : Axis M} (f : Frame path R) (facts : Facts M)
    (h : Chosen G P A z) (tr : R5TRReadback.Transitive A)
    (l : A.lt (G.col z j) (G.col z i)) : ¬P.lt (G.col z j) (G.col z i) := by
  intro p
  have g := cheaper h (h.1.1 _) l p tr
  obtain ⟨u,t,e⟩ := R5TRBooks.tail (f:=f) facts z j
  refine g.2 ⟨u,⟨?_,?_⟩,t⟩
  · intro n
    obtain ⟨k,r,_⟩ := e n
    rw [r]; exact h.1.1 _
  intro n
  obtain ⟨k,r,r'⟩ := e n
  rw [r,r']; exact h.1.2 _

/-- A mixed occurrence on a chosen final mother. The mother retains its
marks on both pages. The child has the actual extra stamp. -/
structure Site (r : Span a) (q tok w x : M.R) (i s l : M.N) : Prop where
  issued : Issued a q tok i x
  selected : r.mothers.has (G.col q i)
  first : ∀ t, (old G).has t → G.edge (R5TRBooks.selected a.W a.H) t (G.col q i)
  marked : ∀ t, r.p.axis.has t → G.edge r.p.marks t (G.col q i)
  final : r.p.cursor.atCut r.top (G.col q i) = R5TRTerminal.pos R (col f (G.col q i)) (grade G (m-1))
  stopped : R5TRPropagate.entry R (col f x) (R5TRTerminal.pos R (col f x)
    (OmegaY.PTO.Sentence.num G.ar.raw m)) = R.zero
  child : ∃ u e, x = name G s u (limit R (col f x)) e ∧
    program pr_column R (R.pair (f.p.stateAt s) u) = R.S (col f x) ∧
    l = lengthAt f s u (col f x)
  cheaper : R5TRPrice.cost f x < R5TRPrice.cost f (G.col q i)
  close : Near a w x G.zero

/-- Arbitrarily late along the *same* internal mixed stream, including
arbitrarily large actual physical times and read lengths. -/
theorem sites (hm : 2 ≤ m) (actual : R5TRJoined.Actual a)
    (tr : (R5TRCursor.program a).Trace (m-1) st v) (ch : Chosen G a.P v.r.mothers q)
    (sign : G.edge (tokens a.W a.F) Q tok) (h : Stream G (B).has (B).lt z)
    (good : ¬(Request.pool a).bad q) :
    ∃ w, Branch a q tok w ∧ ∀ b, ∃ k, ∀ n, k < n →
      ∃ i s l, b < i ∧ b < s ∧ b < l ∧ Site v.r q tok w (G.col z n) i s l ∧ Near a w (G.col z n) b := by
  obtain ⟨_,_,pre⟩ := R5TRCursor.fromTrace tr
  obtain ⟨w,m,lim⟩ := later actual ch sign h good
  refine ⟨w,m,fun b => ?_⟩
  obtain ⟨k,t⟩ := lim (R.M.S b) b
  obtain ⟨j,u⟩ := timeEscape h sign b
  refine ⟨max k j,fun n p => ?_⟩
  obtain ⟨lt,lt'⟩ := max_lt_iff.mp p
  obtain ⟨⟨i,g,is⟩,near⟩ := t _ lt
  obtain ⟨s,y,e,src,c⟩ := R5TRBooks.source f (sourced is.1)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,p⟩ := physical is
  have time := u n lt' s y e (by rw [src,aliasMother])
  have first := R5TRPage.marked ch i
  exact ⟨i,s,_,(R.M.next _ _).mp g,time,long near src c,
    ⟨is,ch.1.1 i,first.1,first.2,(pre σ).stop _ (ch.1.1 i).1,R5TRSibling.endAt hm is.1,
      ⟨_,_,src,c,rfl⟩,p,retreat (by rw [Ground.zero,f.p.zero,R.z]; exact R.M.zero _) near⟩,near⟩

/-- Both coordinates increase in actual price. Child prices use the
extended support, leaving the old price carrier unchanged. -/
structure Pair (r : Span a) (q tok w x y : M.R) (i s l j t k : M.N) : Prop where
  upper : Site r q tok w x i s l
  lower : Site r q tok w y j t k
  index : i < j
  time : s < t
  length : l < k
  motherLt : r.mothers.lt (G.col q j) (G.col q i)
  motherPrice : a.P.lt (G.col q i) (G.col q j)
  childLt : ((pool a).row q).lt y x
  childPrice : (tie a).lt x y

/-- Only a closed-interval witness in the real old request pool is needed.
Both cutoffs are internal. The second can depend on the entire upper site. -/
def Separates (r : Span a) (q tok : M.R) := ∀ w, Branch a q tok w →
  ∃ b, ∀ i s l x, b < i → b < s → b < l → Site r q tok w x i s l → Near a w x b →
    ∃ c, ∀ j t k y, c < j → c < t → c < k → Pair r q tok w x y i s l j t k → Near a w y c →
      ∃ p, ((Request.pool a).row q).has p ∧ ¬ ((pool a).row q).lt p y ∧ ¬ ((pool a).row q).lt x p

theorem strictly {A P : Axis M} (f : Frame path R) (facts : Facts M) (price : Paid P)
    (sub : ∀ x, A.has x → P.has x) (h : Chosen G P A z) (tr : R5TRReadback.Transitive A)
    (irr : ∀ x, A.has x → ¬A.lt x x) (l : A.lt (G.col z j) (G.col z i)) :
    P.lt (G.col z i) (G.col z j) := by
  rcases price.order.tri _ _ (sub _ (h.1.1 i)) (sub _ (h.1.1 j)) with p|p|p
  · exact p
  · exact (irr _ (h.1.1 j) (by rwa [p] at l)).elim
  exact (increasing f facts h tr l p).elim

theorem mixedIrr (h : (B).has x) : ¬(B).lt x x := by
  obtain ⟨p,u,_⟩ := uniqueRead h (program pr_skip R (col f x))
  exact fun t => irr u ((comparison u u).mp t)

theorem ofSeparates (hm : 2 ≤ m) (actual : R5TRJoined.Actual a)
    (tr : (R5TRCursor.program a).Trace (m-1) st v) (ch : Chosen G a.P v.r.mothers q)
    (sign : G.edge (tokens a.W a.F) Q tok) (sep : Separates v.r q tok)
    (bad : (pool a).bad q) : (Request.pool a).bad q := by
  by_contra good
  obtain ⟨z,h,_⟩ := choice a bad
  obtain ⟨w,br,lim⟩ := sites hm actual tr ch sign h.1 good
  obtain ⟨k,empty⟩ := gap actual sign h.1 good
  obtain ⟨b,u⟩ := sep w br
  obtain ⟨m₀,z₀⟩ := lim b
  let n := R.M.S (max k m₀)
  obtain ⟨kn,mn⟩ := max_lt_iff.mp (R.M.lt_next (max k m₀))
  obtain ⟨i,s,l,hi,hs,hl,x,x'⟩ := z₀ n mn
  obtain ⟨c,g⟩ := u _ _ _ _ hi hs hl x x'
  let d := max (max i s) (max l c)
  obtain ⟨m₁,z₁⟩ := lim d
  let o := R.M.S (max n m₁)
  obtain ⟨no,mo⟩ := max_lt_iff.mp (R.M.lt_next (max n m₁))
  obtain ⟨j,t,r,hj,ht,hr,y,y'⟩ := z₁ o mo
  have low : c ≤ d := (le_max_right l c).trans (le_max_right _ _)
  have ij := (max_lt_iff.mp (max_lt_iff.mp hj).1).1
  have st := (max_lt_iff.mp (max_lt_iff.mp ht).1).2
  have lr := (max_lt_iff.mp (max_lt_iff.mp hr).2).1
  have mlt := (byIndex (rowDefined v.r) (motherTrans v.r) (fun _ => motherIrr actual) ch.1 j i).mpr
    (by rwa [R.less])
  have mp := strictly (A:=v.r.mothers) f facts a.price.paid (fun _ m => a.price.support _ (v.r.sound.source _ m.1.1))
    ch (motherTrans v.r) (fun _ => motherIrr actual) mlt
  have clt := descent h.1 no
  have cp := strictly (A:=B) f facts (tiePaid a) (fun _ m => (supports a).mpr (.inr ⟨q,m⟩)) h
    (fun _ _ _ a b c => R5TRSibling.trans a b c) (fun _ => mixedIrr) clt
  obtain ⟨p,hp,l₁,l₂⟩ := g _ _ _ _ (low.trans_lt hj) (low.trans_lt ht) (low.trans_lt hr)
    ⟨x,y,ij,st,lr,mlt,mp,clt,cp⟩ (retreat low y')
  exact (empty n o kn p hp).elim l₁ l₂

/-- Recover pairwise separation even if the old pool has only unrelated
approximants. No simultaneous selection of their logs is involved. -/
theorem separates (r : Span a) (sign : G.edge (tokens a.W a.F) Q tok)
    (cover : Reflects a q tok) : Separates r q tok := by
  intro w br
  by_cases live : ∀ b d, ∃ i x, b ≤ i ∧ Issued a q tok i x ∧ Near a w x d
  · refine ⟨G.zero,fun _ _ _ x _ _ _ site near => ?_⟩
    obtain ⟨_,u,⟨i,l⟩,_⟩ := near
    obtain ⟨p,hp,g⟩ := cover w br live (G.succ i)
    have h : (B).has p := (member sign).mpr (.inl hp)
    have lt : (B).lt p x := closer u l g
    obtain ⟨_,v,⟨j,t⟩,_⟩ := g
    refine ⟨G.succ j,fun _ _ _ y _ _ _ pair close => ⟨p,hp,?_,?_⟩⟩
    · exact fun rev => mixedIrr h (R5TRSibling.trans h pair.lower.issued.1 h rev (closer v t close))
    exact fun rev => mixedIrr h (R5TRSibling.trans h site.issued.1 h lt rev)
  push Not at live
  obtain ⟨b,d,n⟩ := live
  refine ⟨max b d,fun i _ _ x hi _ _ site near => ?_⟩
  exact (n i x (max_lt_iff.mp hi).1.le site.issued (retreat (le_max_right _ _) near)).elim
end
end R5TRSiblingBound
