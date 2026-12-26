import R5TRAssembly
import R5TRCursorGrade
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace R5TRPage
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRHigher R5TRBooks
open R5TRAssembly
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {facts : Facts M} {a : Start f facts} {s t b x y : M.R} {i j : M.N}

/-- Focus the original table on any actual name, including the free name. -/
def focus (a : Start f facts) (b : M.R) : Table G :=
  { a.B b with α := b, fibres := R5TRBooks.fibre a.W a.F f a.cmp a.H a.w b }

theorem tag (a : Start f facts) (b : M.R) (x : M.R) (i : M.N) (z : M.R) :
    (focus a b).tag R x i z ↔ Tag f x i z := tagAt a.W a.F f a.w a.cmp a.H a.P b x i z

theorem lettersAt (a : Start f facts) (hb : (axis a.W).has b) : Table.Letters f (focus a b) := by
  have k := letters a.W a.F f facts a.w a.L a.H a.P b a.writes a.price.paid a.tails
  refine ⟨k.names,k.tie,.inr hb,(notAbsent a.W hb).symm,k.least,k.source,k.same,k.earlier,
    k.priority,k.asymm,?_⟩
  intro x y i j p q H dx dy u v l r
  have g := memHead a.W a.F f a.writes dx (i:=i) (b:=b) (.inr ⟨p,_,u,(lookupAt f x p b).mp l⟩)
  have h := memHead a.W a.F f a.writes dy (i:=j) (b:=b) (.inr ⟨q,H,v,(lookupAt f y q b).mp r⟩)
  have e := erase facts (L:=a.L) g h ⟨p,u⟩
  rw [bareIff (a:=(y,j)) (k:=q) (J:=H) v] at e
  exact (compareAt a.W f a.L x i y j).trans (e.trans (or_congr Iff.rfl
    (and_congr Iff.rfl (compareAt a.W f a.L x (R.S i) y (R.S j)).symm)))

theorem missing (h : M.upper x (domain a.W a.F f)) (e : Tag f x i (absent G)) :
    R5TRPropagate.entry R (col f x) i = R.zero := by
  rcases e with v|⟨_,_,_,v⟩
  · exact v.1
  exact (notAbsent a.W (refMem a.writes ((domainAt _ _ _ _).mp h).2 v) rfl).elim

theorem fixed {g : M.N} (h : M.upper x (domain a.W a.F f)) (e : Tag f x i (absent G))
    (l : i ≤ j) (k : j ≤ R5TRTerminal.pos R (col f x) g) : j = i := by
  refine le_antisymm (le_of_not_gt fun lt => ?_) l
  obtain ⟨_,_,u⟩ := R5TRCursor.slotBelow facts (lt.trans_le k)
  rw [missing h e,←f.p.succ,←f.p.zero] at u
  exact G.ar.succ_ne _ u.symm

omit [LinearOrder M.N] [Zero M.N] in
theorem oldPair (d : Paid (old G)) (h : Adj (old G) t s) :
    ∃ i, (t = event G i false ∧ s = event G i true) ∨
      (t = event G i true ∧ s = event G (G.succ i) false) := by
  obtain ⟨ht,hs,l,prev⟩ := h
  have gap (z) (hz : (old G).has z) (u : (old G).lt t z) (v : (old G).lt z s) : False := by
    rcases prev z hz v with rfl|e
    · exact d.order.irrefl _ ht u
    exact d.order.irrefl _ ht (d.order.trans _ _ _ ht hz ht u e)
  rcases R5TRPropagate.view G ht with rfl|⟨i,p,rfl⟩
  · exact (notLast G d hs l).elim
  rcases R5TRPropagate.view G hs with rfl|⟨j,q,rfl⟩
  · exact (gap _ (here G (G.succ i) false) (seqLt G (.inl (G.ar.lt_succ _))) (prior G _ _)).elim
  rcases increasing G d l with lt|⟨rfl,rfl,rfl⟩
  · cases p
    · exact (gap _ (here G i true) (seqLt G (.inr ⟨rfl,rfl,rfl⟩)) (seqLt G (.inl lt))).elim
    cases q
    · rcases Words.triN G j (G.succ i) with v|rfl|v
      · exact ((G.ar.succ _ _).mpr lt v).elim
      · exact ⟨i,.inr ⟨rfl,rfl⟩⟩
      exact (gap _ (here G (G.succ i) false) (seqLt G (.inl (G.ar.lt_succ _))) (seqLt G (.inl v))).elim
    exact (gap _ (here G j false) (seqLt G (.inl lt)) (seqLt G (.inr ⟨rfl,rfl,rfl⟩))).elim
  exact ⟨_,.inl ⟨rfl,rfl⟩⟩

theorem bareStop (h : M.upper x (domain a.W a.F f))
    (e : Tag f x (index R (col f x) (R.S i)) (absent G)) :
    index R (col f x) (R.S (R.S i)) = index R (col f x) (R.S i) := by
  apply fixed (a:=a) (g:=grade G 0) h e
  · exact min_le_min_right _ (by rw [R.s]; exact (R.M.lt_next _).le)
  change _ ≤ R5TRCursor.endAt f 0 x
  rw [R5TRCursor.endZero facts]
  exact min_le_right _ _

theorem naked (a : Start f facts) : (Page.naked a).Adjacent a := by
  intro s t hs p b x y dx dy hx hy cmp
  obtain ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := oldPair (Page.naked a).paid ⟨p.1,hs,p.2⟩
  · simp only [Page.cmp,Page.naked,finitePos] at hx cmp ⊢
    exact ⟨⟨_,hx,.inl rfl⟩,cmp⟩
  obtain ⟨z,_,u⟩ := Page.nakedTotal a _ hs _ dx
  obtain ⟨w,_,v⟩ := Page.nakedTotal a _ hs _ dy
  have src := (Page.nakedSound a).source x dx.1
  have dst := (Page.nakedSound a).source y dy.1
  have hb := (memHead a.W a.F f a.writes src hx).2
  simp only [Page.cmp,Page.naked,finitePos,Ground.succ,f.p.succ] at hx hy u v cmp ⊢
  rcases hb with h|h
  · change b = absent G at h
    subst b
    rw [bareStop src hx,bareStop dst hy]
    exact ⟨⟨_,hx,.inl rfl⟩,cmp⟩
  have l := lettersAt a h
  have T := tag a b
  exact ⟨⟨z,u,(Table.advance facts l (n:=i) src ((T _ _ _).mpr hx) ((T _ _ _).mpr u)).1⟩,
    Table.compareStep facts l (n:=i) src dst ((T _ _ _).mpr hx) ((T _ _ _).mpr hy)
      ((T _ _ _).mpr u) ((T _ _ _).mpr v) cmp⟩
end
end R5TRPage
