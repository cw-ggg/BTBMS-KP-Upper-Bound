import R5TRBoundaryNative
import R5TRPhysicalCoverEnd
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000
namespace R5TRBoundary
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRRegistration R5TRReadback R5TRClock R5TRAlignment.Frame
open R5TRAssembly R5TRBooks R5TRPropagate R5TRFibres R5TRPrice
open R5TRSplit (raw owner)
open R5TRPhysicalCover (Move ending)
open R5TRNeighbors (mapped oldIndex)
open R5TRNest (Logged atPrefix idNum)
open OmegaY.PTO.Sentence
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {x y e g : M.R} {s X Y i j H J k b : M.N}
local notation "dist" => R5TRTrack.sub R (program pr_number R X) (program pr_number R Y)
local notation "up" => raiseE R (owner R Y) dist
local notation "dx" => M.upper x (domain a.W a.F f)
local notation "dy" => M.upper y (domain a.W a.F f)
local notation "K" => Span.key a

section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (B : RawModel P)
def Offset (X Y k : N) :=
  let u := owner B Y
  let v := owner B X
  let w := R5TRTrack.shift B u (R5TRTrack.sub B (program pr_number B X) (program pr_number B Y)) k
  program pr_number B Y < program pr_number B X →
    (k < u → w = k ∧ k < v) ∧ (¬ k < u → ¬w < v ∧
      program Frozen.pr_diff B (B.pair k u) = program Frozen.pr_diff B (B.pair w v))
end

theorem offset (facts : Facts M) (X Y k : M.N) : Offset R X Y k := by
  have t := transfer facts R (P:=fun B z => Offset B (B.left z) (B.left (B.right z)) (B.right (B.right z)))
    (by unfold Offset; dsimp only; track_pr) (by
      intro z
      unfold Offset owner R5TRTrack.shift R5TRTrack.sub
      action_std
      unfold TBMSY.BTBMS.NER.bump
      split <;> omega) (R.pair X (R.pair Y k))
  simp only [R.left_pair,R.right_pair] at t
  exact t

theorem moves (facts : Facts M) (Y d J i : M.N) :
    Move R Y d (raw R J i) (raw R (raiseE R (owner R Y) d J) i) := by
  have t := transfer facts R (P:=fun B z =>
    let Y := B.left (B.left (B.left z))
    let d := B.right (B.left (B.left z))
    let J := B.left (B.right (B.left z))
    let i := B.right (B.right (B.left z))
    let k := B.right z
    let x := raw B J i
    let y := raw B (raiseE B (owner B Y) d J) i
    (x = B.zero → y = B.zero) ∧ (x = B.S B.zero → y = B.S B.zero) ∧
    (x = B.S (B.S k) → y = B.S (B.S (R5TRTrack.shift B (owner B Y) d k))))
    (by dsimp only; track_pr) (by
      intro z
      unfold raw raiseE R5TRTrack.shift
      action_std
      rw [(mapped ..).1]
      simp only [List.getElem?_map]
      generalize ((tapes _).1[(_ : ℕ)]?) = o
      cases o with
      | none => simp
      | some v =>
        simp only [Option.map_some,Option.getD_some]
        exact ⟨fun h => by rw [h]; rfl,fun h => by rw [h]; rfl,fun h => by rw [h]; rfl⟩)
  have h k := t (R.pair (R.pair (R.pair Y d) (R.pair J i)) k)
  simp only [R.left_pair,R.right_pair] at h
  exact ⟨(h i).1,(h i).2.1,fun k => (h k).2.2⟩

theorem recolumn (anc : Ancestor f x y) (hy : dy)
    (ex : G.col x G.zero = mother G s X e) (ey : G.col y G.zero = mother G s Y g)
    {v : M.R} (w : a.D.Whole R (G.col y G.zero) Y J v) :
    a.D.Whole R (G.col x G.zero) X (up J) v := by
  obtain ⟨v',z,_⟩ := a.D.existsWhole R (G.col x G.zero) X (up J)
  intro t
  rw [←z]
  have h := moves (R:=R) facts Y dist J t
  rcases R5TRTrack.view R (raw R J t) with l|⟨q,l⟩
  · rw [R5TRLastWord.close f w l,R5TRLastWord.close f z (h.1 l)]
  rcases R5TRTrack.view R q with rfl|⟨k,rfl⟩
  · rw [R5TRLastWord.start f w l,R5TRLastWord.start f z (h.2.1 l)]
  have cf := offset (R:=R) facts X Y k (anc.numbers facts ex ey)
  have r := h.2.2 k l
  by_cases old : k < owner R Y
  · rw [(cf.1 old).1] at r
    rw [R5TRLastWord.earlier f facts w l old,R5TRLastWord.earlier f facts z r (cf.1 old).2]
    exact congrArg (R5TRLastWord.named G) (anc.lookup facts a.writes hy ey old).symm
  rw [R5TRPhysicalCover.high (f:=f) facts w l old,R5TRPhysicalCover.high (f:=f) facts z r
    (cf.2 old).1,(cf.2 old).2]

theorem keyAt (hx : dx) (ex : G.col x G.zero = mother G s X e)
    (slot : R5TRPropagate.entry R (col f x) i = R.S (R.pair k H)) :
    a.D.Whole R (G.col x G.zero) X H (K x i) := by
  obtain ⟨_,_,_,h,c⟩ := R5TRBooks.source f ((domainAt _ _ _ _).mp hx).1
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans ((congrArg (fun z => G.col z G.zero) h).trans (aliasMother G _ _ _ _)))
  exact R5TRDictionary.whole h ((slot_of_column R facts c i).trans slot)

theorem unraise (facts : Facts M) (lt : program pr_number R Y < program pr_number R X)
    (old : k < owner R X) (read : raw R (up J) i = R.S (R.S k)) :
    k < owner R Y ∧ raw R J i = R.S (R.S k) := by
  have z (t) : R.S t ≠ R.zero := by
    rw [R.z,R.s]; exact ((R.M.zero _).trans_lt (R.M.lt_next _)).ne'
  have h := moves (R:=R) facts Y dist J i
  rcases R5TRTrack.view R (raw R J i) with r|⟨q,r⟩
  · exact (z _ (read.symm.trans (h.1 r))).elim
  rcases R5TRTrack.view R q with rfl|⟨u,rfl⟩
  · exact (z _ (R.succ_injective (read.symm.trans (h.2.1 r)))).elim
  have e := R.succ_injective (R.succ_injective ((h.2.2 u r).symm.trans read))
  have l := offset facts X Y u lt
  have w : u < owner R Y := Classical.byContradiction fun no => (l.2 no).1 (e.trans_lt old)
  rw [←((l.1 w).1.symm.trans e)]
  exact ⟨w,r⟩

structure Compare (D : Frozen G) (R : RawModel M.pred) (u v : M.R) (h j : M.N) : Prop where
  left : Before R h j → D.Lt u v
  same : h = j → u = v
  right : Before R j h → D.Lt v u

theorem compareKeys (anc : Ancestor f x y) (hx : dx) (hy : dy)
    (ex : G.col x G.zero = mother G s X e) (ey : G.col y G.zero = mother G s Y g)
    (sx : R5TRPropagate.entry R (col f x) i = R.S (R.pair k H))
    (sy : R5TRPropagate.entry R (col f y) j = R.S (R.pair b J)) :
    Compare a.D R (K x i) (K y j) H (up J) := by
  have wx := keyAt hx ex sx
  have wy := recolumn anc hy ex ey (keyAt hy ey sy)
  have nums := anc.numbers facts ex ey
  obtain ⟨_,L,D,A,r,E,B,mx,log,lt,pre,my⟩ := anc
  obtain ⟨rfl,rfl,rfl⟩ := motherInj (ex.symm.trans mx)
  obtain ⟨_,rfl,rfl⟩ := motherInj (ey.symm.trans my)
  have lx := atPrefix a.writes hx (i:=L) (D:=D) (A:=A) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ mx
  have ly := atPrefix a.writes hy pre my
  have atX := (slot_of_column R facts lx.2.2 i).trans sx
  have atY := (slot_of_column R facts ly.2.2 j).trans sy
  have oldX {t u} (w : raw R H t = R.S (R.S u)) (o : u < owner R (R.M.atIndex D L)) :=
    oldIndex facts lx.1 atX w o
  have oldY {t u} (w : raw R (raiseE R (owner R (R.M.atIndex D r))
      (R5TRTrack.sub R (idNum R D L) (idNum R D r)) J) t = R.S (R.S u))
      (o : u < owner R (R.M.atIndex D L)) : ∃ v, v < L ∧ u = R.S (idNum R D v) := by
    obtain ⟨o',q⟩ := unraise facts nums o w
    rw [←pre.1 _ le_rfl] at o'
    obtain ⟨v,d,e,_⟩ := oldIndex facts ly.1 atY q o'
    rw [pre.1 _ d.le] at e
    exact ⟨v,d.trans lt,e⟩
  constructor
  · intro before
    apply ending facts a.writes hx lx wx wy before
    intro t u v l r less old
    obtain ⟨i,hi,h,_⟩ := oldX l (less.trans old)
    obtain ⟨j,hj,g⟩ := oldY r old
    exact ⟨i,j,hi,hj,h,g⟩
  · intro same
    rw [same] at wx
    exact (a.D.existsWhole ..).unique wx wy
  intro before
  apply ending facts a.writes hx lx wy wx before
  intro t u v l r less old
  obtain ⟨i,hi,h⟩ := oldY l (less.trans old)
  obtain ⟨j,hj,g,_⟩ := oldX r old
  exact ⟨i,j,hi,hj,h,g⟩

/-- Reflection also covers unpaid heads. Only the letters, not the height words,
need the alphabet order. -/
theorem reflectKeys (anc : Ancestor f x y) (hx : dx) (hy : dy)
    (ex : G.col x G.zero = mother G s X e) (ey : G.col y G.zero = mother G s Y g)
    (sx : R5TRPropagate.entry R (col f x) i = R.S (R.pair k H))
    (sy : R5TRPropagate.entry R (col f y) j = R.S (R.pair b J)) :
    (a.D.Lt (K x i) (K y j) → Before R H (up J)) ∧
    (K x i = K y j → H = up J) ∧ (a.D.Lt (K y j) (K x i) → Before R (up J) H) := by
  have cx := keyAt hx ex sx
  have cy := keyAt hy ey sy
  have mx (t) : a.D.alphabet.has (G.col (K x i) t) := by rw [cx]; exact a.D.letterMem ..
  have my (t) : a.D.alphabet.has (G.col (K y j) t) := by rw [cy]; exact a.D.letterMem ..
  have ne : ¬a.D.Lt (K x i) (K x i) := fun ⟨t,_,l⟩ => a.D.alphabetPaid.order.irrefl _ (mx t) l
  have no (l : a.D.Lt (K x i) (K y j)) (r : a.D.Lt (K y j) (K x i)) : False :=
    ne (R5TRHigher.Run.keyTrans mx my mx l r)
  have m := compareKeys anc hx hy ex ey sx sy
  have tri := (R5TRRegistration.laws R facts H (up J) H).2.2
  refine ⟨fun l => tri.resolve_right ?_,fun q => (tri.resolve_left ?_).resolve_right ?_,
    fun r => (tri.resolve_left (fun u => no (m.left u) r)).resolve_left ?_⟩
  · rintro (h|h)
    · exact ne ((m.same h).symm ▸ l)
    exact no l (m.right h)
  · exact fun h => ne (q.symm ▸ m.left h)
  · exact fun h => ne (q.symm ▸ m.right h)
  exact fun h => ne ((m.same h).symm ▸ r)
end
end R5TRBoundary
