import R5TRLastWordLetters
import R5TRNestReach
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

theorem readExists (D : Frozen G) (h : M.upper x (domain W F f)) (j : M.N) :
    ∃ u, Reads f D (K x j) u := by
  obtain ⟨u,r,_⟩ := available D ((domainAt W F f _).mp h).1 j
  exact ⟨_,(readAt ..).mp r⟩

theorem opening (r : Reads f A (K x j) u) : G.col u R.zero = embed G (stop G) := by
  obtain ⟨_,s,a,l,_,_,_,_,g⟩ := r
  exact start f g (measure R facts _ l _ R.zero).2.2.1

theorem exhausted (h : M.upper x (domain W F f)) (r : Reads f A (K x j) u)
    (e : entry R (col f x) j = R.zero) : G.col u (R.S R.zero) = stop G ∧
    ∃ s a d v, x = name G s a (limit R (col f x)) d ∧
      program pr_column R (R.pair (f.p.stateAt s) a) = R.S (col f x) ∧
      (A).Whole R (mother G s a d) a (trunk R (f.p.stateAt s) a) v ∧
      ∀ i, G.col u (R.S (R.S i)) = G.col v i := by
  obtain ⟨s,a,d,y,t⟩ := R5TRBooks.source f ((domainAt W F f _).mp h).1
  have g := (onSource y t).mp r
  let B := trunk R (f.p.stateAt s) a
  obtain ⟨v,w,_⟩ := (A).existsWhole R (mother G s a d) a B
  have m (i) := (measure R facts (col f x) j B i).2.2.2
  have z := (m R.zero).2.2.2 e
  refine ⟨close f g (by simpa only [block,B,z] using (m R.zero).1),s,a,d,v,y,t,w,?_⟩
  intro i
  have zeroAdd := transfer facts R (P:=fun B n => add B B.zero n = n) (by track_pr)
    (by intro n; unfold add; action_std; omega) i
  exact rawEq f g w (by simpa only [block,B,z,zeroAdd] using (m i).2.1)

theorem naked (h : M.upper x (domain W F f)) (r : Reads f A (K x j) u)
    (t : bare f (x,j)) (s : Reads f A (K x (R.S j)) v) :
    G.col u (two R) = stop G ∧ ∀ i, G.col u (R.S (R.S (R.S i))) = G.col v (R.S i) := by
  obtain ⟨n,a,g,y,z⟩ := R5TRBooks.source f ((domainAt W F f _).mp h).1
  obtain ⟨k,e⟩ := t
  have p (i) := (frontAt R facts _ _ (trunk R (f.p.stateAt n) a) _ _ i e).2.1 rfl
  have w := (onSource y z).mp r
  exact ⟨close f w (p R.zero).1,fun i => rawEq f w ((onSource y z).mp s) (p i).2⟩

theorem positive (h : M.upper x (domain W F f)) (r : Reads f A (K x j) u)
    (e : entry R (col f x) j = R.S (R.pair k H)) (nz : H ≠ R.zero) :
    G.col u (two R) = embed G (stop G) := by
  obtain ⟨n,a,g,y,z⟩ := R5TRBooks.source f ((domainAt W F f _).mp h).1
  exact start f ((onSource y z).mp r) ((frontAt R facts _ _ _ _ _ R.zero e).2.2 nz)

include facts in
theorem nextHead (c : Chart G (axis W) (Update f) F) (h : M.upper x (domain W F f)) (i : M.N) :
    ∃ b, head W f (x,R.S i) b := by
  rcases R5TRTrack.view R (entry R (col f x) (R.S i)) with z|⟨p,z⟩
  · exact ⟨_,memHead W F f c h (.inl ⟨z,rfl⟩)⟩
  have e : entry R (col f x) (R.S i) = R.S (R.pair (R.left p) (R.right p)) := by
    rwa [R.pair_unpair]
  obtain ⟨b,v⟩ := R5TRNest.later facts c h e
  exact ⟨_,memHead W F f c h (.inr ⟨_,_,e,v⟩)⟩

include facts in
theorem cutHead (c : Chart G (axis W) (Update f) F) (h : M.upper x (domain W F f)) (s : M.R) :
    ∃ b, head W f (x,pos f s x) b := by
  obtain ⟨z,b,g,w⟩ := (domainAt W F f _).mp h
  have first := memHead W F f c h (writtenTag facts c z g w)
  rw [finitePos,Ground.zero,f.p.zero] at first
  have t (n : M.N) : R.S R.zero ≤ R.S n := by rw [R.s,R.M.next,R.z]; exact R.M.lt_next_iff.mpr (R.M.zero _)
  by_cases v : limit R (col f x) < R.S R.zero
  · rw [R5TRPropagate.index,min_eq_right v.le] at first
    unfold R5TRBooks.pos
    split
    · exact ⟨b,by rw [R5TRPropagate.index,min_eq_right (v.le.trans (t _))]; exact first⟩
    exact ⟨b,first⟩
  have l : R.S R.zero ≤ pos f s x := by
    unfold R5TRBooks.pos
    split
    · exact le_min (t _) (le_of_not_gt v)
    exact le_of_not_gt v
  rcases R5TRTrack.view R (pos f s x) with e|⟨i,e⟩
  · rw [e,R.s] at l; exact ((R.M.lt_next _).not_ge l).elim
  rw [e]; exact nextHead facts c h i
end
end R5TRLastWord
