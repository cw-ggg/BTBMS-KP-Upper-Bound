import R5TRLastWordCursor
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRLastWord
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback R5TRSplit
open Primrec (fst snd const)
noncomputable section
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window Table limit)
open R5TRBooks
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R) (D : Frozen G)
variable {D} {u v p : M.R} {a H i k B j : M.N} (facts : Facts M)
variable {f} {W : Window G} {F : M.F} {x b y d : M.R}
local notation "A" => frozen W f facts
local notation "K" => Table.key (G:=G)
open R5TRPropagate (entry event last)

def Trail (D : Frozen G) (U V : M.N → M.R) := ∃ i, (∀ j, j < i → U j = V j) ∧ D.alphabet.lt (U i) (V i)

theorem strip (R : RawModel M.pred) {U V : M.N → M.R} (e : U R.zero = V R.zero)
    (h : D.alphabet.has (U R.zero)) :
    Trail D U V ↔ Trail D (fun i => U (R.S i)) (fun i => V (R.S i)) := by
  have lt (i j) : R.S i < R.S j ↔ i < j := by rw [R.s,R.M.lt_next_iff,R.M.next]
  constructor
  · rintro ⟨i,t,l⟩
    rcases R5TRTrack.view R i with rfl|⟨j,rfl⟩
    · exact (D.alphabetPaid.order.irrefl _ h (by rwa [←e] at l)).elim
    exact ⟨j,fun _ u => t _ ((lt _ _).mpr u),l⟩
  rintro ⟨j,t,l⟩
  refine ⟨R.S j,?_,l⟩
  intro i g
  rcases R5TRTrack.view R i with rfl|⟨k,rfl⟩
  · exact e
  exact t _ ((lt _ _).mp g)

theorem trail (R : RawModel M.pred) : D.Lt u v ↔ Trail D (G.col u) (G.col v) := by
  simp only [Frozen.Lt,Words.wins,Words.same,Trail,R.less]

theorem skipOpen (r : Reads f A (K x i) u) (s : Reads f A (K y j) v) :
    (A).Lt u v ↔ Trail A (fun n => G.col u (R.S n)) (fun n => G.col v (R.S n)) :=
  (trail R).trans (strip R ((opening facts r).trans (opening facts s).symm) (mem r _))

open scoped Classical
theorem headValue (c : Chart G (axis W) (Update f) F) (h : M.upper x (domain W F f))
    (r : Reads f A (K x i) u) (a : head W f (x,i) b) :
    G.col u (R.S R.zero) = if b = absent G then stop G else named G b := by
  rcases a.1 with ⟨z,rfl⟩|⟨k,J,e,t⟩
  · rw [if_pos rfl]; exact (exhausted facts h r z).1
  rw [if_neg (notAbsent W (refMem c ((domainAt W F f _).mp h).2 t))]
  exact namedAt facts c h r e t

theorem skipHead (c : Chart G (axis W) (Update f) F) (h : M.upper x (domain W F f))
    (g : M.upper y (domain W F f)) (r : Reads f A (K x i) u) (s : Reads f A (K y j) v)
    (a : head W f (x,i) b) (t : head W f (y,j) b) :
    (A).Lt u v ↔ Trail A (fun n => G.col u (R.S (R.S n))) (fun n => G.col v (R.S (R.S n))) :=
  (skipOpen facts r s).trans (strip R ((headValue facts c h r a).trans
    (headValue facts c g s t).symm) (mem r _))

theorem cancel (c : Chart G (axis W) (Update f) F) (h : M.upper x (domain W F f))
    (g : M.upper y (domain W F f)) (z : Same W f (x,i) (y,j)) :
    G.edge (L f W facts) (K x i) (K y j) ↔ G.edge (L f W facts) (K x (R.S i)) (K y (R.S j)) := by
  obtain ⟨⟨b,a,t⟩,p,q⟩ := z
  obtain ⟨u,r⟩ := readExists A h i
  obtain ⟨v,s⟩ := readExists A g j
  obtain ⟨u',r'⟩ := readExists A h (R.S i)
  obtain ⟨v',s'⟩ := readExists A g (R.S j)
  obtain ⟨m,n⟩ := naked facts h r p r'
  obtain ⟨l,k⟩ := naked facts g s q s'
  rw [onReads facts r s,onReads facts r' s',skipHead facts c h g r s a t,skipOpen facts r' s']
  refine (strip (U:=fun n => G.col u (R.S (R.S n))) (V:=fun n => G.col v (R.S (R.S n))) R (m.trans l.symm) (mem r _)).trans ?_
  simp only [n,k]

theorem headWins (c : Chart G (axis W) (Update f) F) (h : M.upper x (domain W F f))
    (g : M.upper y (domain W F f)) (a : head W f (x,i) b) (t : head W f (y,j) d)
    (l : (names W).lt b d) : G.edge (L f W facts) (K x i) (K y j) := by
  obtain ⟨u,r⟩ := readExists A h i
  obtain ⟨v,s⟩ := readExists A g j
  rw [onReads facts r s,skipOpen facts r s]
  refine ⟨R.zero,fun n e => (by rw [R.z] at e; exact ((R.M.zero _).not_gt e).elim),?_⟩
  dsimp only
  rw [headValue facts c h r a,headValue facts c g s t]
  rcases l with ⟨e,y|y⟩|⟨x,y,l⟩
  · rw [if_pos (show b = absent G from e),if_neg (notAbsent W y)]
    exact .inl ⟨⟨_,rfl,rfl⟩,.inl ⟨_,.inr ⟨_,.inl ⟨_,y,rfl⟩,rfl⟩,rfl⟩⟩
  · exact (y.1 rfl).elim
  rw [if_neg (notAbsent W x),if_neg (notAbsent W y)]
  have m : (sum G (axis W) (numbers G)).lt (G.pair (G.numeral G.zero) b)
      (G.pair (G.numeral G.zero) d) := .inl ⟨⟨_,x,rfl⟩,.inr ⟨_,_,l,rfl,rfl⟩⟩
  exact .inr ⟨⟨_,.inr ⟨_,.inl ⟨_,x,rfl⟩,rfl⟩,rfl⟩,⟨_,.inr ⟨_,.inl ⟨_,y,rfl⟩,rfl⟩,rfl⟩,
    _,_,.inr ⟨⟨_,.inl ⟨_,x,rfl⟩,rfl⟩,⟨_,.inl ⟨_,y,rfl⟩,rfl⟩,_,_,m,rfl,rfl⟩,rfl,rfl⟩

theorem bareWins (c : Chart G (axis W) (Update f) F) (h : M.upper x (domain W F f))
    (g : M.upper y (domain W F f)) (a : head W f (x,i) b) (t : head W f (y,j) b)
    (p : bare f (x,i)) (q : ¬bare f (y,j)) : G.edge (L f W facts) (K x i) (K y j) := by
  obtain ⟨u,r⟩ := readExists A h i
  obtain ⟨v,s⟩ := readExists A g j
  obtain ⟨u',r'⟩ := readExists A h (R.S i)
  rw [onReads facts r s,skipHead facts c h g r s a t]
  refine ⟨R.zero,fun n e => (by rw [R.z] at e; exact ((R.M.zero _).not_gt e).elim),?_⟩
  rcases t.1 with ⟨_,rfl⟩|⟨k,H,e,_⟩
  · rcases a.1 with ⟨z,_⟩|⟨_,_,_,w⟩
    · obtain ⟨k,u⟩ := p
      have z' := u.symm.trans z
      rw [R.s,R.z] at z'
      exact ((R.M.zero _).not_gt ((R.M.lt_next _).trans_eq z')).elim
    exact (notAbsent W (refMem c ((domainAt W F f _).mp h).2 w) rfl).elim
  change (A).alphabet.lt (G.col u (two R)) (G.col v (two R))
  rw [(naked facts h r p r').1,positive facts g s e (fun z => q ((bareIff e).mpr z))]
  exact .inl ⟨⟨_,rfl,rfl⟩,.inl ⟨_,.inl ⟨_,rfl,rfl⟩,rfl⟩⟩
end
end R5TRLastWord
