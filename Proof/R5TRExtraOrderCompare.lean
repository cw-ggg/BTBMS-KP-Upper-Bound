import R5TRExtraOrderRead
import R5TRDictionaryPayload
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRExtraOrder
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRSibling (AtName Chain dictionary readName)
open R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {F F' : M.F} {W : Window G} {q tok p b d t y x : M.R} {i j k : M.N}
open R5TRLastWord
open R5TRSplit (owner len)
variable {u v z α : M.R} {H J l : M.N}
local notation "K" => Table.key (G:=G)
variable (f W) (facts : Facts M)
local notation "D" => dictionary W f facts

/-- Direct comparison of frozen remaining words at arbitrary cursor positions. -/
def cmp := (binary_family G (earlierLow f D)).choose

variable {f W}
local notation "C₁" => cmp f W facts

theorem edge (r : Reads f D (K x i) u) (s : Reads f D (K y j) v) :
    G.edge C₁ (K x i) (K y j) ↔ (D).Lt u v := by
  rw [cmp,(binary_family G (earlierLow f D)).choose_spec]
  refine ⟨?_,fun h => ⟨_,_,r,s,h⟩⟩
  rintro ⟨_,_,a,b,h⟩
  rwa [R5TRLastWord.single a r,R5TRLastWord.single b s] at h

theorem oldRead (h : M.upper x (domain W F f)) (o : Chart G (axis W) (Update f) F) :
    Reads f D (K x i) u ↔ Reads f (frozen W f facts) (K x i) u := by
  obtain ⟨src,_,k,g⟩ := (domainAt ..).mp h
  obtain ⟨s,b,d,e,t⟩ := R5TRBooks.source f src
  rw [onSource e t,onSource e t]
  rw [e,aliasMother] at g
  unfold Frozen.Whole Frozen.letter
  rw [R5TRSibling.readOld facts W (chartRegistered o k g)]

/-- The original book comparison agrees on the original domain at every cut. -/
theorem oldAtCut (o : Chart G (axis W) (Update f) F) (h : M.upper x (domain W F f))
    (g : M.upper y (domain W F f)) (s : M.R) :
    G.edge C₁ (K x (pos f s x)) (K y (pos f s y)) ↔
      G.edge (C f W facts) (K x (pos f s x)) (K y (pos f s y)) := by
  obtain ⟨_,r⟩ := readExists D h (pos f s x)
  obtain ⟨_,t⟩ := readExists D g (pos f s y)
  exact (edge facts r t).trans ((onDomain facts o h g s).trans (onReads facts
    ((oldRead facts h o).mp r) ((oldRead facts g o).mp t))).symm

theorem skip (r : Reads f D (K x i) u) (s : Reads f D (K y j) v) :
    G.edge C₁ (K x i) (K y j) ↔ Trail D (fun n => G.col u (R.S n)) (fun n => G.col v (R.S n)) := by
  have op {w a} (h : Reads f D a w) : G.col w R.zero = embed G (stop G) := by
    obtain ⟨_,_,_,l,_,_,_,_,g⟩ := h
    exact R5TRLastWord.start f g (measure R facts _ l _ R.zero).2.2.1
  exact (edge facts r s).trans ((trail R).trans (strip R ((op r).trans (op s).symm) (mem r _)))

namespace Back
variable (c : Back W F f)
include c

theorem namedAt (h : M.upper x (domain W F f)) (r : Reads f D (K x i) u)
    (e : entry R (col f x) i = R.S (R.pair k H)) (t : AtName f (G.col x G.zero) k b) :
    G.col u (R.S R.zero) = named G b := by
  obtain ⟨z,w⟩ := (domainAt W F f _).mp h
  obtain ⟨s,a,g,y,h⟩ := R5TRBooks.source f z
  have q := c.query facts w t
  rw [y,aliasMother] at q
  obtain ⟨_,_,_,rfl,_,rfl,l,_⟩ := R5TRTrack.parent R facts (f.p.valid s)
    ((slot_of_column R facts h i).trans e)
  rw [←q]
  refine R5TRLastWord.earlier f facts ((onSource y h).mp r) ((frontAt R facts _ _ _ _ _ R.zero e).1) ?_
  rw [owner,R.s,R.M.lt_next_iff,R.M.next]; exact l

include facts in
theorem first (z : Static f x) (w : Past W F (G.col x G.zero) b) :
    ∃ k H, entry R (col f x) (program pr_skip R (col f x)) = R.S (R.pair k H) ∧
      AtName f (G.col x G.zero) k b := by
  obtain ⟨s,L,U,A,_,_,eq,chain,_,sig,_⟩ := c _ _ w.1 w.2
  obtain ⟨_,_,_,e,g⟩ := R5TRBooks.source f z
  have m := eq
  rw [e,aliasMother] at m
  obtain ⟨rfl,rfl,rfl⟩ := motherInj m
  obtain ⟨_,J,r,l,_⟩ := chain.2 L (R.M.lt_next _)
  obtain rfl := R.succ_injective (r.symm.trans g)
  refine ⟨_,J,?_,_,_,_,_,L,eq,chain,R.M.lt_next _,rfl,sig⟩
  unfold entry
  rw [←(firstLaw R facts _).2.2.2]; exact l

theorem visible (z : Static f x) (w : Past W F (G.col x G.zero) t)
    (l : program pr_skip R (col f x) ≤ j) (e : entry R (col f x) j = R.S (R.pair k H)) :
    ∃ b, AtName f (G.col x G.zero) k b ∧ (axis W).has b ∧ (b = t ∨ (axis W).lt b t) ∧
      G.col ((D).data (G.col x G.zero)) k = b := by
  suffices ∃ b, AtName f (G.col x G.zero) k b by
    obtain ⟨b,r⟩ := this
    exact ⟨b,r,(c.bound w r).1,(c.bound w r).2,c.query facts ⟨_,w.1,w.2⟩ r⟩
  rcases l.eq_or_lt with rfl|lt
  · obtain ⟨_,_,u,v⟩ := c.first facts z w
    have b := congrArg R.left (R.succ_injective (e.symm.trans u))
    rw [R.left_pair,R.left_pair] at b
    rw [b]; exact ⟨_,v⟩
  rcases R5TRTrack.view R j with he|⟨r,rfl⟩
  · rw [he,R.z] at lt; exact ((R.M.zero _).not_gt lt).elim
  obtain ⟨s,L,U,A,_,_,eq,h,_⟩ := c _ _ w.1 w.2
  obtain ⟨_,_,_,n,g⟩ := R5TRBooks.source f z
  have m := eq
  rw [n,aliasMother] at m
  obtain ⟨rfl,rfl,rfl⟩ := motherInj m
  obtain ⟨i,u,k',_⟩ := R5TRSibling.locateChain facts h ((slot_of_column R facts g _).trans e)
  exact ⟨_,_,_,_,_,i,eq,h,u,k',rfl⟩
end Back

def Height (f : Frame path R) (W : Window G) (facts : Facts M) (x : M.R) (H : M.N) (z : M.R) :=
  ∃ s a d, x = name G s a (limit R (col f x)) d ∧ (dictionary W f facts).Whole R (mother G s a d) a H z

theorem segment (h : M.upper x (domain W F f)) (r : Reads f D (K x i) u)
    (e : entry R (col f x) i = R.S (R.pair k H)) (key : Height f W facts x H z) :
    ∃ w, Reads f D (K x (R.S i)) w ∧ R5TRDictionary.Segment D R z H
      (fun n => G.col u (R.S (R.S n))) (fun n => G.col w (R.S n)) := by
  obtain ⟨s,a,d,b,t⟩ := R5TRBooks.source f ((domainAt W F f _).mp h).1
  obtain ⟨_,_,_,l,p⟩ := key
  obtain ⟨rfl,rfl,_,rfl⟩ := nameInj (b.symm.trans l)
  obtain ⟨w,v⟩ := readExists D h (R.S i)
  have m (n) := slotAt R facts _ _ (trunk R (f.p.stateAt s) a) _ _ n e
  have g := (onSource b t).mp r
  refine ⟨w,v,⟨_,_,p⟩,fun _ => mem r _,?_,fun n => rawEq f g ((onSource b t).mp v) (m n).2.2⟩
  intro n le
  rcases le.eq_or_lt with rfl|lt
  · exact (close f g (m R.zero).2.1).trans ((D).padded f facts p (by rw [R.less]; exact lt_irrefl _)).symm
  exact rawEq f g p ((m n).1 lt)

theorem heightExists (h : Static f x) (H : M.N) : ∃! z, Height f W facts x H z := by
  obtain ⟨s,a,d,e,_⟩ := R5TRBooks.source f h
  obtain ⟨z,b,single⟩ := (D).existsWhole R (mother G s a d) a H
  refine ⟨z,⟨s,a,d,e,b⟩,?_⟩
  rintro y ⟨_,_,_,l,q⟩
  obtain ⟨rfl,rfl,_,rfl⟩ := nameInj (e.symm.trans l)
  exact single _ q

/-- A shared name, even a free one, can be cancelled at independently chosen cursors. -/
theorem Back.heads (c : Back W F f) (h : M.upper x (domain W F f)) (g : M.upper y (domain W F f))
    (e : entry R (col f x) i = R.S (R.pair k H)) (d : entry R (col f y) j = R.S (R.pair l J))
    (a : AtName f (G.col x G.zero) k b) (m : AtName f (G.col y G.zero) l b)
    (p : Height f W facts x H u) (q : Height f W facts y J v) :
    G.edge C₁ (K x i) (K y j) ↔ (D).Lt u v ∨
      u = v ∧ G.edge C₁ (K x (R.S i)) (K y (R.S j)) := by
  obtain ⟨a₁,r⟩ := readExists D h i
  obtain ⟨a₂,t⟩ := readExists D g j
  obtain ⟨_,r',z⟩ := segment facts h r e p
  obtain ⟨_,t',w⟩ := segment facts g t d q
  exact ((skip facts r t).trans ((strip (U:=fun n => G.col a₁ (R.S n)) (V:=fun n => G.col a₂ (R.S n)) R ((c.namedAt facts h r e a).trans
    (c.namedAt facts g t d m).symm) (mem r _)).trans (R5TRDictionary.payload f facts z w))).trans
    (or_congr Iff.rfl (and_congr Iff.rfl (skip facts r' t').symm))

/-- A strict difference of physical names already decides the two tails. -/
theorem Back.headWins (c : Back W F f) (h : M.upper x (domain W F f)) (g : M.upper y (domain W F f))
    (e : entry R (col f x) i = R.S (R.pair k H)) (r : entry R (col f y) j = R.S (R.pair l J))
    (a : AtName f (G.col x G.zero) k b) (m : AtName f (G.col y G.zero) l d)
    (lt : (axis W).lt b d) : G.edge C₁ (K x i) (K y j) := by
  obtain ⟨_,s⟩ := readExists D h i
  obtain ⟨_,t⟩ := readExists D g j
  obtain ⟨_,_,hb,wb⟩ := (domainAt ..).mp h
  obtain ⟨_,_,hd,wd⟩ := (domainAt ..).mp g
  have u := (c.bound ⟨hb,wb⟩ a).1
  have v := (c.bound ⟨hd,wd⟩ m).1
  rw [skip facts s t]
  refine ⟨R.zero,fun n z => ?_,?_⟩
  · rw [R.z] at z; exact ((R.M.zero _).not_gt z).elim
  dsimp only
  rw [c.namedAt facts h s e a,c.namedAt facts g t r m]
  have w : (sum G (axis W) (numbers G)).lt (G.pair (G.numeral G.zero) b)
      (G.pair (G.numeral G.zero) d) := .inl ⟨⟨_,u,rfl⟩,.inr ⟨_,_,lt,rfl,rfl⟩⟩
  exact .inr ⟨⟨_,.inr ⟨_,.inl ⟨_,u,rfl⟩,rfl⟩,rfl⟩,⟨_,.inr ⟨_,.inl ⟨_,v,rfl⟩,rfl⟩,rfl⟩,
    _,_,.inr ⟨⟨_,.inl ⟨_,u,rfl⟩,rfl⟩,⟨_,.inl ⟨_,v,rfl⟩,rfl⟩,_,_,w,rfl,rfl⟩,rfl,rfl⟩
end
end R5TRExtraOrder
