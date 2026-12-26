import R5TRNeighborsCut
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

theorem slice (facts : Facts M) (u : l ≤ t) (w : t < r) (v : r ≤ width R H) :
    sub R t l < width R (part R H l r) ∧
    add R (offset R H l) (offset R (part R H l r) (sub R t l)) = offset R H t := by
  have tr := transfer facts R (P:=fun B z =>
    let H := B.left z
    let l := B.left (B.right z)
    let t := B.left (B.right (B.right z))
    let r := B.right (B.right (B.right z))
    ¬t < l → t < r → ¬ width B H < r → sub B t l < width B (part B H l r) ∧
      add B (offset B H l) (offset B (part B H l r) (sub B t l)) = offset B H t)
    (by dsimp only; track_pr) (by
      intro z
      unfold width add sub offset part
      action_std
      intro a b c
      have m := not_lt.mp a
      have n := not_lt.mp c
      rw [concat _ m,List.length_append]
      simp only [portion,TBMSY.Band.list_columns,List.length_drop,List.length_take,min_eq_left n,
        List.take_drop,List.take_take,Nat.add_sub_of_le m,min_eq_left b.le]
      exact ⟨by omega,trivial⟩) (R.pair H (R.pair l (R.pair t r)))
  simp only [R.left_pair,R.right_pair,not_lt] at tr
  exact tr u w v

theorem reduce (facts : Facts M) (u : l ≤ d) : add R l (sub R d l) = d := by
  have tr := transfer facts R (P:=fun B z => ¬ B.right z < B.left z →
      add B (B.left z) (sub B (B.right z) (B.left z)) = B.right z)
    (by track_pr) (by intro z; unfold add sub; action_std; omega) (R.pair l d)
  simp only [R.left_pair,R.right_pair,not_lt] at tr
  exact tr u

theorem nondecrease (facts : Facts M) (u : add R l i ≤ add R l j) : i ≤ j :=
  le_of_not_gt fun h => (addLt facts _ h).not_ge u

theorem cancel (facts : Facts M) (u : add R l i = add R l j) : i = j :=
  le_antisymm (nondecrease facts u.le) (nondecrease facts u.ge)

theorem sum (facts : Facts M) (u : i < count R a H) :
    add R (beginAt R a H i) (len R (piece R a H i)) = finishAt R a H i := by
  obtain ⟨e,v⟩ := bounds facts u
  exact ((span R facts _ _ _ i).2.2 (not_lt.mpr e) (not_lt.mpr v)).2.1

variable {f}

theorem zeroRoot (facts : Facts M) (src : f.At s a j k H) : leftEnd R a H R.zero = R.zero := by
  have z : R.zero ≤ width R H := by rw [R.z]; exact R.M.zero _
  rcases z.eq_or_lt with e|e
  · have out : ¬R.zero < count R a H := fun l =>
      ((laws R facts _ _ _ R.zero).1 l).1.not_ge (by rw [←e,R.z]; exact R.M.zero _)
    exact ((laws R facts _ _ _ R.zero).2.1 out).trans e.symm
  obtain ⟨i,⟨l,p,_⟩,_⟩ := partition facts src _ e
  have bound : leftEnd R a H R.zero ≤ leftEnd R a H i := by
    rcases (show R.zero ≤ i by rw [R.z]; exact R.M.zero _).eq_or_lt with rfl|lt
    · exact le_rfl
    exact (((laws R facts _ _ _ _).1 (lt.trans l)).2.2 lt).le
  exact le_antisymm (bound.trans (not_lt.mp p)) (by rw [R.z]; exact R.M.zero _)
end
end R5TRNeighbors
