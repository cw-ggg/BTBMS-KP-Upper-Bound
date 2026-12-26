import R5TRAssemblyData
import R5TRLastWord
import R5TRNeighborsFrozen
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4000
namespace R5TRDictionary
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRTrack R5TRSplit R5TRLastWord R5TRNeighbors
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) (facts : Facts M)
  {D : Frozen G} {p q x y : M.R} {a b H J i : M.N}

include f facts in
theorem endAt (h : D.Whole R p a H x) (g : D.Whole R q b J y)
    (s : Words.same G x y i) (l : len R H < i) : len R H = len R J := by
  have e := (span R facts H i i i).2.1
  obtain ⟨t,u⟩ := synchronize f facts h g s (t:=width R H) le_rfl (e.le.trans l.le)
  rw [e] at u
  rcases t.eq_or_lt with eq|lt
  · rw [u,eq,(span R facts J i i i).2.1]
  have z := s _ (by rw [R.less]; exact l)
  rw [D.padded f facts h (by rw [R.less]; exact lt_irrefl _),u,readOpen f facts g lt] at z
  exact (apart G _ _ z).elim

include facts in
theorem skipPrefix {U V : M.N → M.R} (n : M.N) (eq : ∀ i, i < n → U i = V i)
    (mem : ∀ i, D.alphabet.has (U i)) :
    Trail D U V ↔ Trail D (fun i => U (add R n i)) (fun i => V (add R n i)) := by
  constructor
  · rintro ⟨i,h,l⟩
    have le : n ≤ i := le_of_not_gt fun t => D.alphabetPaid.order.irrefl _ (mem i)
      (by rwa [←eq _ t] at l)
    refine ⟨sub R i n,fun j u => h _ ((addLt facts n u).trans_eq (reduce facts le)),?_⟩
    dsimp only; rwa [reduce facts le]
  rintro ⟨i,h,l⟩
  refine ⟨_,?_,l⟩
  intro j t
  rcases lt_or_ge j n with u|u
  · exact eq j u
  have k : sub R j n < i := by
    by_contra! ge
    have m := t.trans_le (show add R n i ≤ add R n (sub R j n) from
      ge.eq_or_lt.elim (fun e => by rw [e]) (fun e => (addLt facts n e).le))
    exact m.ne (reduce facts u).symm
  simpa only [reduce facts u] using h _ k

structure Segment (D : Frozen G) (R : RawModel M.pred) (x : M.R) (H : M.N)
    (U U' : M.N → M.R) : Prop where
  full : ∃ p a, D.Whole R p a H x
  mem : ∀ i, D.alphabet.has (U i)
  eq : ∀ i, i ≤ len R H → U i = G.col x i
  tail : ∀ i, U (R.S (add R (len R H) i)) = U' i

variable {U U' V V' : M.N → M.R}
include f facts in
theorem wins (h : Segment D R x H U U') (g : Segment D R y J V V')
    (w : Words.wins G D.alphabet x y i) : Trail D U V := by
  obtain ⟨_,_,s⟩ := h.full
  obtain ⟨_,_,t⟩ := g.full
  have v := beforeEnd facts f t w
  have u : i ≤ len R H := le_of_not_gt fun d => v.not_ge (by rw [←endAt f facts s t w.1 d]; exact d.le)
  refine ⟨i,fun j l => ?_,?_⟩
  · rw [h.eq _ (l.le.trans u),g.eq _ (l.le.trans v.le),w.1 _ (by rw [R.less]; exact l)]
  rw [h.eq _ u,g.eq _ v.le]; exact w.2

include f facts in
theorem eraseEqual (h : Segment D R x H U U') (g : Segment D R x J V V') :
    Trail D U V ↔ Trail D U' V' := by
  obtain ⟨_,_,s⟩ := h.full
  obtain ⟨_,_,t⟩ := g.full
  have l : len R H < R.S (len R H) := by rw [R.s]; exact R.M.lt_next _
  have e := endAt f facts s t (fun _ _ => rfl) l
  have common (i) (k : i < R.S (len R H)) : U i = V i := by
    rw [R.s,R.M.lt_next_iff] at k
    rw [h.eq i k,g.eq i (k.trans e.le)]
  rw [skipPrefix (R:=R) facts _ common h.mem]
  have shift (i j : M.N) : add R (R.S i) j = R.S (add R i j) := by
    rw [←(R5TRBooks.sumLaw facts R i j).2,R5TRBooks.addSucc facts]
  simp only [shift,h.tail]
  simp only [e,g.tail]

include f facts in
theorem payload (h : Segment D R x H U U') (g : Segment D R y J V V') :
    Trail D U V ↔ D.Lt x y ∨ x = y ∧ Trail D U' V' := by
  constructor
  · intro l
    by_cases e : x = y
    · subst y; exact .inr ⟨rfl,(eraseEqual f facts h g).mp l⟩
    obtain ⟨i,s,t⟩ := Words.first G e
    have mk {z : M.R} {K : M.N} {W W' : M.N → M.R} (a : Segment D R z K W W') :
        D.alphabet.has (G.col z i) := by
      obtain ⟨_,_,r⟩ := a.full
      rw [r]; exact D.letterMem ..
    rcases D.alphabetPaid.order.tri _ _ (mk h) (mk g) with lt|eq|lt
    · exact .inl ⟨i,s,lt⟩
    · exact (t eq).elim
    obtain ⟨j,p,a⟩ := l
    obtain ⟨k,q,b⟩ := wins f facts g h (i:=i) ⟨fun _ v => (s _ v).symm,lt⟩
    rcases lt_trichotomy j k with r|rfl|r
    · exact (D.alphabetPaid.order.irrefl _ (h.mem j) (by rwa [q j r] at a)).elim
    · exact (D.alphabetPaid.order.irrefl _ (h.mem j)
        (D.alphabetPaid.order.trans _ _ _ (h.mem j) (g.mem j) (h.mem j) a b)).elim
    exact (D.alphabetPaid.order.irrefl _ (g.mem k) (by rwa [p k r] at b)).elim
  rintro (⟨i,w⟩|⟨rfl,v⟩)
  · exact wins f facts h g w
  exact (eraseEqual f facts h g).mpr v
end
end R5TRDictionary
