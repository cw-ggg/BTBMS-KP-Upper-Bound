import R5TRPriceShared
import R5TRPriceCover
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRPrice
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open scoped R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {X : Type} {Γ : Ctx M X}
  {W : Window G} {F H C : M.F} {P : Axis M} {x y z q tok t : M.R}
variable {v b u : M.R} {L : M.F} {w : HasW G}
variable {k i : M.N} (facts : Facts M)
open OneY.PairPTO OneY.PairPTO.Calibration Encodable Denumerable
open GapStudy.ThreeSort.Arithmetic OmegaY.PTO.Sentence
open R5TRLastWord (named)
variable {s a r n j : M.N} {e g h : M.R} {D : Frozen G}
local notation "D₀" => frozen W f facts
local notation "dist" => sub R (program pr_number R r) (program pr_number R a)

include facts in
theorem Ancestor.numbers (anc : Ancestor f x y) (ex : G.col x G.zero = mother G s r e)
    (ey : G.col y G.zero = mother G s a g) : program pr_number R a < program pr_number R r := by
  obtain ⟨_,_,_,_,_,_,_,dx,l,lt,_,dy⟩ := anc
  obtain ⟨_,rfl,_⟩ := motherInj (dx.symm.trans ex)
  obtain ⟨_,rfl,_⟩ := motherInj (dy.symm.trans ey)
  exact (l.record facts).increasing facts _ _ lt le_rfl

include facts in
theorem diffAdd (R : RawModel M.pred) {m n k : M.N} (l : m < n) (p : ¬k < R.S n) :
    add R (sub R n m) (program Frozen.pr_diff R (R.pair k (R.S n))) =
    program Frozen.pr_diff R (R.pair k (R.S m)) := by
  have t := transfer facts R (P:=fun B z => B.left z < B.left (B.right z) →
      ¬ B.right (B.right z) < B.S (B.left (B.right z)) →
      add B (sub B (B.left (B.right z)) (B.left z))
        (program Frozen.pr_diff B (B.pair (B.right (B.right z)) (B.S (B.left (B.right z))))) =
        program Frozen.pr_diff B (B.pair (B.right (B.right z)) (B.S (B.left z))))
    (by track_pr) (by intro z; unfold add R5TRTrack.sub; action_std; omega) (R.pair m (R.pair n k))
  simp only [R.left_pair,R.right_pair] at t
  exact t l p

omit [LinearOrder M.N] [Zero M.N] in
theorem nameLt {b : M.R} (hb : D.names.has b) (k : M.N) :
    D.alphabet.lt (named G b) (embed G (embed G (embed G (G.numeral k)))) := by
  have u : (sum G D.names (numbers G)).has (G.pair (G.numeral G.zero) b) := .inl ⟨_,hb,rfl⟩
  have t : (sum G D.names (numbers G)).has (embed G (G.numeral k)) := .inr ⟨_,⟨_,rfl⟩,rfl⟩
  exact .inr ⟨⟨_,.inr ⟨_,u,rfl⟩,rfl⟩,⟨_,.inr ⟨_,t,rfl⟩,rfl⟩,_,_,
    .inr ⟨⟨_,u,rfl⟩,⟨_,t,rfl⟩,_,_,.inl ⟨⟨_,hb,rfl⟩,.inl ⟨_,⟨_,rfl⟩,rfl⟩⟩,rfl,rfl⟩,rfl,rfl⟩

/-- The same physical token is read relative to two ancestors. The old
names agree below a, intermediate names become offsets and the remaining
positions rebase exactly. -/
theorem Ancestor.promote (anc : Ancestor f x y) (c : Chart G (axis W) (Update f) F)
    (dy : M.upper y (domain W F f)) (ex : G.col x G.zero = mother G s r e)
    (ey : G.col y G.zero = mother G s a g) (n i : M.N) :
    let u := (D₀).letter R (G.col x G.zero) r n i
    let v := (D₀).letter R (G.col y G.zero) a n i
    shift G R dist u v ∨ shift G R dist u u ∧ (D₀).alphabet.lt u v := by
  have lt := anc.numbers facts ex ey
  have bound : R.S (program pr_number R a) ≤ R.S (program pr_number R r) := by
    rw [R.s]; exact (R.M.next _ _).mpr (lt.trans (R.M.lt_next _))
  unfold Frozen.letter
  dsimp only
  split
  · exact .inl (.inl ⟨_,rfl,rfl⟩)
  split
  · exact .inl (.inr ⟨_,_,rfl,rfl,.inl ⟨_,rfl,rfl⟩⟩)
  unfold Ground.succ Ground.pack
  rw [f.p.succ,R.less,f.p.pack]
  split
  · next h =>
    split
    · next a' =>
      rw [anc.lookup facts c dy ey a']
      exact .inl (.inr ⟨_,_,rfl,rfl,.inr ⟨_,_,rfl,rfl,.inl ⟨_,rfl,rfl⟩⟩⟩)
    exact .inr ⟨.inr ⟨_,_,rfl,rfl,.inr ⟨_,_,rfl,rfl,.inl ⟨_,rfl,rfl⟩⟩⟩,
      nameLt (D:=D₀) ((D₀).support _ _ ((D₀).single _).choose_spec.1 _) _⟩
  next h =>
    rw [if_neg (fun l => h (lt_of_lt_of_le l bound))]
    exact .inl (.inr ⟨_,_,rfl,rfl,.inr ⟨_,_,rfl,rfl,.inr ⟨_,_,rfl,rfl,
      ⟨_,rfl,congrArg G.numeral (diffAdd facts R lt h)⟩⟩⟩⟩)

/-- A shifted copy of the entire child tape, padded to the right, is
pointwise bounded by the same raw subtree as viewed at the sender. -/
theorem Ancestor.promoteAt (anc : Ancestor f x y) (c : Chart G (axis W) (Update f) F)
    (dy : M.upper y (domain W F f)) (ex : G.col x G.zero = mother G s r e)
    (ey : G.col y G.zero = mother G s a g) (hx : (D₀).Whole R (G.col x G.zero) r n u)
    (hy : (D₀).Whole R (G.col y G.zero) a n v) (p : shift G R dist (G.col u i) b) :
    b = G.col v i ∨ (D₀).alphabet.lt b (G.col v i) := by
  rw [hx i] at p
  rw [hy i]
  have un := (shiftStrict (R:=R) facts D₀ (dist)).one _ ((D₀).letterMem R (G.col x G.zero) r n i)
  rcases anc.promote facts c dy ex ey n i with eq|⟨eq,lt⟩
  · exact .inl (un.unique p eq)
  exact .inr (by rwa [un.unique p eq])

/-- The common left context can be any internal length. Only the
truncated original at the sender is needed for this inequality. -/
theorem Ancestor.truncated (anc : Ancestor f x y) (c : Chart G (axis W) (Update f) F)
    (dy : M.upper y (domain W F f)) (ex : G.col x G.zero = mother G s r e)
    (ey : G.col y G.zero = mother G s a g) (hx : (D₀).Whole R (G.col x G.zero) r n u)
    (hy : (D₀).Whole R (G.col y G.zero) a n v)
    (before : ∀ i, i < j → G.col z i = G.col h i)
    (copy : ∀ i, shift G R dist (G.col u (R.S i)) (G.col z (add R j i)))
    (whole : ∀ i, G.col h (add R j i) = G.col v (R.S i)) :
    z = h ∨ (D₀).Lt z h := by
  by_cases eq : z = h
  · exact .inl eq
  obtain ⟨i,pre,ne⟩ := Words.first G eq
  have le : j ≤ i := le_of_not_gt (fun l => ne (before i l))
  obtain ⟨t,rfl⟩ := decompose (R:=R) facts le
  refine .inr ⟨_,pre,?_⟩
  rw [whole] at ne ⊢
  exact (anc.promoteAt facts c dy ex ey hx hy (copy t)).resolve_left ne

end
end R5TRPrice
