import R5TRNeighborsSupport
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRNeighbors
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

variable {f} {A tag : M.R} {L U : M.N}

theorem unshift (facts : Facts M) (old : k < owner R a)
    (v : raw R (copy R a l r H) t = R.S (R.S k)) : raw R H t = R.S (R.S k) := by
  have ne (n) : R.S n ≠ R.zero := by
    rw [R.z,R.s]; exact ((R.M.zero _).trans_lt (R.M.lt_next _)).ne'
  have d := displace (R:=R) facts a l r H t
  rcases view R (raw R H t) with h|⟨u,h⟩
  · exact (ne _ (v.symm.trans ((d k).2.1 h))).elim
  rcases view R u with rfl|⟨n,rfl⟩
  · exact (ne _ (R.succ_injective (v.symm.trans ((d k).2.2.1 h)))).elim
  have e := R.succ_injective (R.succ_injective (((d n).2.2.2 h).symm.trans v))
  have tr := transfer facts R (P:=fun B z =>
    let x := B.left (B.left z)
    let l := B.right (B.left z)
    let d := B.left (B.right z)
    let n := B.right (B.right z)
    let y := R5TRTrack.shift B (B.S (add B x l)) d n
    y < x → n = y) (by dsimp only; track_pr) (by
      intro z
      unfold add R5TRTrack.shift
      action_std
      unfold TBMSY.BTBMS.NER.bump
      split <;> omega) (R.pair (R.pair (owner R a) l) (R.pair (sub R r l) n))
  simp only [R.left_pair,R.right_pair] at tr
  have eq := (tr (e.trans_lt old)).trans e
  rwa [←eq]

theorem sourcePiece (facts : Facts M) (h : i < count R a H)
    (read : raw R (piece R a H i) t = R.S (R.S k)) :
    raw R H (add R (beginAt R a H i) t) = R.S (R.S k) := by
  obtain ⟨u,v⟩ := bounds facts h
  refine (((span R facts H _ _ t).2.2 (not_lt.mpr u) (not_lt.mpr v)).2.2.1 ?_).trans read
  by_contra bad
  have e := read.symm.trans (padding R facts (by rw [R.less]; exact bad))
  rw [R.z,R.s] at e
  exact ((R.M.zero _).trans_lt (R.M.lt_next _)).ne' e

theorem atName (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (h : (axis W).has tag) (edge : G.edge F tag (mother G s (R.M.atIndex U L) (data G L U A)))
    (log : Log f s L U A) (pos : i < L) :
    G.col ((frozen W f facts).data (mother G s (R.M.atIndex U L) (data G L U A)))
      (owner R (R.M.atIndex U i)) = G.col A i := by
  have ord := R5TRBooks.sorted chart tag h _ _ _ _ edge
  have q := ((binary_family G (allLow W f)).choose_spec _ _).mp
    ((frozen W f facts).single (mother G s (R.M.atIndex U L) (data G L U A))).choose_spec.1
  exact (querySingle W f facts _ _).unique (q _) (.inl ⟨⟨s,L,U,A,i,rfl,log,pos,rfl,rfl⟩,(ord _ pos).1⟩)

theorem oldOrdered (facts : Facts M) (chart : Chart G (axis W) (Update f) F)
    (written : Written G (axis W) F (mother G s a p)) (src : f.At s a j k H)
    (h : R.S i < count R a H) :
    OldOrder (frozen W f facts) R (mother G s a p) a (piece R a H (R.S i)) (shifted R a H i) := by
  obtain ⟨tag,mem,edge⟩ := written
  obtain ⟨_,L,U,A,log,eq⟩ := chartRegistered chart mem edge
  obtain ⟨rfl,rfl,rfl⟩ := motherInj eq
  intro t x y left right lt old
  have small : i < R.S i := by rw [R.s]; exact R.M.lt_next _
  obtain ⟨u,l,e,_⟩ := oldIndex facts log src (sourcePiece facts h left) (lt.trans old)
  obtain ⟨v,r,g,_⟩ := oldIndex facts log src (sourcePiece facts (small.trans h) (unshift facts old right)) old
  rw [e,g,atName facts chart mem edge log l,atName facts chart mem edge log r]
  have a := R5TRBooks.sorted chart tag mem _ _ _ _ edge
  apply (a v r).2.2 u
  rw [e,g,owner,owner,R.s] at lt
  have less := (R.M.next _ _).mp (R.M.lt_next_iff.mp lt)
  rcases lt_trichotomy u v with w|rfl|w
  · exact w
  · exact (lt_irrefl _ less).elim
  exact (less.not_ge ((log.record facts).increasing facts _ _ w l.le).le).elim
end
end R5TRNeighbors
