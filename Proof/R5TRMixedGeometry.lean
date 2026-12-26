import R5TRClosedKeysNative
import R5TRRestoreWins
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRMixed
open R5TRNeighbors
open R5TRLastWord (trunk)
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

variable {f}

def Rooted (f : Frame path R) (a H : M.N) := ∃ s c,
  program pr_column R (R.pair (f.p.stateAt s) a) = R.S c ∧ H = trunk R (f.p.stateAt s) a

theorem initial (facts : Facts M) (src : Rooted f a H) : leftEnd R a H R.zero = R.zero := by
  obtain ⟨s,c,col,rfl⟩ := src
  let H := trunk R (f.p.stateAt s) a
  have z : R.zero ≤ width R H := by rw [R.z]; exact R.M.zero _
  rcases z.eq_or_lt with e|e
  · have out : ¬R.zero < count R a H := fun l =>
      ((laws R facts _ _ _ R.zero).1 l).1.not_ge (by rw [←e,R.z]; exact R.M.zero _)
    exact ((laws R facts _ _ _ R.zero).2.1 out).trans e.symm
  obtain ⟨i,⟨l,p,_⟩,_⟩ := R5TRClosed.partition facts (f.p.valid s) col e
  have bound : leftEnd R a H R.zero ≤ leftEnd R a H i := by
    rcases (show R.zero ≤ i by rw [R.z]; exact R.M.zero _).eq_or_lt with rfl|lt
    · exact le_rfl
    exact (((laws R facts _ _ _ _).1 (lt.trans l)).2.2 lt).le
  exact le_antisymm (bound.trans (not_lt.mp p)) (by rw [R.z]; exact R.M.zero _)

theorem noRight (facts : Facts M) (src : Rooted f a H)
    (h : D.Whole R p a H x) (g : D.Whole R q b J y)
    (e : Words.wins G D.alphabet x y d) (l : i < count R a H) (r : i < count R b J)
    (same : leftEnd R a H i = leftEnd R b J i) (fin : finishAt R b J i ≤ d)
    (v : rightEnd R b J i < rightEnd R a H i) : False := by
  let t := rightEnd R b J i
  have lt : i < R.S i := by rw [R.s]; exact R.M.lt_next _
  have ll : leftEnd R a H i < t := by rw [same]; exact ((laws R facts _ _ _ _).1 r).2.2 lt
  have u : owner R a < parentAt R H t := by
    have lt := v.trans_le (bounds facts l).2
    refine lt_of_le_of_ne (not_lt.mp ?_) (Ne.symm ((laws R facts _ _ _ _).2.2 ll v))
    obtain ⟨s,c,col,rfl⟩ := src
    exact ((R5TRClosed.shape facts (f.p.valid s) a c t col).1 lt).2
  have w : R.S i < count R b J := by
    by_contra ne
    have q := (laws R facts (owner R b) J (R.S i) i).2.1 ne
    change offset R J (startAt R (owner R b) J (R.S i)) ≤ d at fin
    rw [q,(span R facts J i i i).2.1] at fin
    exact (beforeEnd facts f g e).not_ge fin
  obtain ⟨rv,par,_⟩ := (laws R facts _ _ _ i).1 w
  have lv : t < width R H := v.trans_le (bounds facts l).2
  have eq : offset R J t = offset R H t :=
    (synchronize f facts g h (fun j k => (e.1 j k).symm) rv.le fin).2
  have m : offset R J t < d := by
    refine lt_of_le_of_ne fin ?_
    intro z
    apply different h e
    rw [←z,readOpen f facts g rv,eq,readOpen f facts h lv]
  have rev := directed f facts h g lv rv u par
  rw [←eq] at rev
  exact impossible h g e (by rw [R.s]; exact (R.M.next _ _).mpr m) rev

theorem geometry (facts : Facts M) (src : Rooted f a H) (dst : Rooted f b J)
    (h : D.Whole R p a H x) (g : D.Whole R q b J y) (e : Words.wins G D.alphabet x y d) :
    ∃ i, Geometry R a H b J d i := by
  obtain ⟨i,ne,prior⟩ := boundary f a H b J d
  have sync (t) (l : t < i) : Aligned R a H b J (R.S t) ∧ finishAt R a H t ≤ d := by
    obtain ⟨u,_,eq,w⟩ := prior t l
    have same := (synchronize f facts h g e.1 (bounds facts u).2 w).2
    change offset R H (rightEnd R a H t) = offset R J (rightEnd R a H t) at same
    exact ⟨⟨eq,same.trans (congrArg (offset R J) eq)⟩,w⟩
  have start (t) (l : t ≤ i) : Aligned R a H b J t ∧ beginAt R a H t ≤ d := by
    rcases G.ar.pred t with ht|⟨v,ht⟩
    · change t = G.zero at ht
      unfold Ground.zero at ht
      rw [f.p.zero] at ht
      subst t
      unfold Aligned beginAt
      rw [initial facts src,initial facts dst,(span R facts H i i i).1,(span R facts J i i i).1,R.z]
      exact ⟨⟨rfl,rfl⟩,R.M.zero _⟩
    change G.succ v = t at ht
    unfold Ground.succ at ht
    rw [f.p.succ] at ht
    subst t
    exact sync v (by rw [R.s] at l; exact (R.M.next _ _).mp l)
  have earlier (t) (l : t < i) := prior t l
  have first := start i le_rfl
  have liveJ : i < count R b J := by
    by_contra z
    have v := first.2
    rw [first.1.2] at v
    unfold beginAt leftEnd at v
    rw [(laws R facts _ _ _ i).2.1 z,(span R facts J i i i).2.1] at v
    exact (beforeEnd facts f g e).not_ge v
  refine ⟨i,?_,liveJ,?_⟩
  · intro t l
    obtain ⟨u,v,_,w⟩ := earlier t l
    have al := (start t l.le).1
    refine ⟨u,v,al,cancel (R:=R) facts (l:=beginAt R a H t) ?_,w⟩
    rw [sum facts u,al.2,sum facts v]
    exact (sync t l).1.2
  rcases le_or_gt (count R a H) i with out|li
  · exact .inl out
  refine .inr ⟨li,first.1,?_⟩
  have bh := bounds facts li
  have bj := bounds facts liveJ
  have longer (u : rightEnd R b J i < rightEnd R a H i) : d < finishAt R b J i :=
    lt_of_not_ge fun w => noRight facts src h g e li liveJ first.1.1 w u
  rcases le_or_gt (finishAt R a H i) d with p|p
  · have ⟨t,eq⟩ := synchronize f facts h g e.1 bh.2 p
    have less : rightEnd R a H i < rightEnd R b J i := by
      rcases lt_trichotomy (rightEnd R a H i) (rightEnd R b J i) with l|l|l
      · exact l
      · exact (ne ⟨li,liveJ,l,p⟩).elim
      exact ((longer l).not_ge ((strictOffset facts l t).le.trans (eq.ge.trans p))).elim
    have u : leftEnd R b J i ≤ rightEnd R a H i := first.1.1.ge.trans bh.1
    obtain ⟨k,w⟩ := slice facts u less bj.2
    refine .inr ⟨p,nondecrease (R:=R) facts (l:=beginAt R a H i) ?_,_,k,
      cancel (R:=R) facts (l:=beginAt R a H i) ?_⟩
    · rw [sum facts li,first.1.2,sum facts liveJ]
      exact eq.le.trans (strictOffset facts less bj.2).le
    rw [sum facts li,first.1.2]
    exact eq.trans w.symm
  have limit : d < finishAt R b J i := by
    by_contra! w
    have ⟨t,eq⟩ := synchronize f facts g h (fun t l => (e.1 t l).symm) bj.2 w
    rcases lt_trichotomy (rightEnd R b J i) (rightEnd R a H i) with u|u|u
    · exact (longer u).not_ge w
    · exact p.not_ge (by unfold R5TRSplit.finishAt; rw [←u,←eq]; exact w)
    exact p.not_ge ((strictOffset facts u t).le.trans (eq.ge.trans w))
  have plus := reduce (R:=R) facts first.2
  have inside (t : M.N) (lt : d < add R (beginAt R a H i) t) : sub R d (beginAt R a H i) < t := by
    by_contra! l
    rw [←plus] at lt
    rcases l.eq_or_lt with w|w
    · rw [w] at lt; exact lt_irrefl _ lt
    exact lt.not_ge (addLt facts _ w).le
  exact .inl ⟨_,inside _ (by rw [sum facts li]; exact p),
    inside _ (by rw [first.1.2,sum facts liveJ]; exact limit),plus.symm⟩
end
end R5TRMixed
