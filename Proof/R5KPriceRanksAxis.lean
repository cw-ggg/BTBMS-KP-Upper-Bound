import R5KLiveJobs
import R5KIndexedHostSource
import OneYTruth.OmegaPTO.Unary
set_option autoImplicit false
noncomputable section
namespace R5KPriceRanks
open Ordinal OmegaY.PTO
variable {X : Type} [LinearOrder X] {k n c : ℕ}

structure Axis (X : Type) [LinearOrder X] where
  W : Bands 1 1 X
  label : ℕ → ℕ → X
  cap : X
  inc : ∀ k, StrictMono (label k)
  high : ∀ k a, label k a < cap
  low : cap < W.p
  stable : ∀ k m, k ≤ m → ∀ a, label m (R5KLiveKeys.changeLetter k m R5KLowerRestart.unitSite a) = label k a

def index (k a : ℕ) : Ordinal.{0} := if a ≤ k then a else omega0 + (a-k : ℕ)

theorem axisExists [WellFoundedLT X] (W : Bands 1 1 X) : Nonempty (Axis X) := by
  let r : X → X → Prop := (· < ·)
  let p := typein r W.p
  have fp : omega0 ^ p = p := W.fixed
  have pos : 0 < p := (opow_pos p omega0_pos).trans_eq fp
  have one : 1 < p := by
    have o : omega0 ≤ p := by simpa [fp] using
      (isNormal_opow one_lt_omega0).strictMono.monotone (Order.one_le_iff_pos.mpr pos : 1 ≤ p)
    exact one_lt_omega0.trans_le o
  have l : omega0 < p := by simpa [fp] using (isNormal_opow one_lt_omega0).strictMono one
  have pr := isPrincipal_add_omega0_opow p
  rw [fp] at pr
  have b := pr l l
  have full : p < type r := typein_lt_type _ _
  obtain ⟨d,hd⟩ := typein_surj r (b.trans full)
  have small (k a : ℕ) : index k a < omega0 + omega0 := by
    unfold index; split
    · exact (natCast_lt_omega0 _).trans_le le_self_add
    exact add_lt_add_right (natCast_lt_omega0 _) _
  choose h e using fun k a => typein_surj r ((small k a).trans (b.trans full))
  refine ⟨⟨W,h,d,?_,?_,(typein_lt_typein r).mp (hd.trans_lt b),?_⟩⟩
  · intro k a b ab
    apply (typein_lt_typein r).mp
    rw [e,e]; unfold index; split_ifs
    · exact Nat.cast_lt.mpr ab
    · exact (natCast_lt_omega0 _).trans_le le_self_add
    · omega
    exact add_lt_add_right (Nat.cast_lt.mpr (by omega)) _
  · intro k a
    exact (typein_lt_typein r).mp ((e _ _).trans_lt ((small _ _).trans_eq hd.symm))
  intro k m le a
  apply (typein_inj r).mp
  rw [e,e]
  simp only [index,R5KLiveKeys.changeLetter,show (⇑R5KLowerRestart.unitSite) = id by rfl,id_eq]
  split_ifs <;> first | omega | rfl | exact congrArg (fun t : ℕ => (t : Ordinal.{0})) (by omega) | exact congrArg (fun t : ℕ => omega0 + (t : Ordinal.{0})) (by omega)
namespace Axis
variable (A : Axis X)

def Edge (k a : ℕ) (x y : X) := a < k+6 ∧ A.W.R 0 (axis 0 (A.label k a)) x y

theorem weaken {a b : ℕ} {x y : X} (e : A.Edge k a x y) (l : b < a) (s : A.cap < x) :
    A.Edge k b x y := ⟨l.trans e.1,A.W.weaken e.2 ((axis_fits ..).mpr ((A.high _ _).trans s).le)
      (headKey_lt (A.inc _ l) _ _).le⟩

def Good (n : ℕ) (f : ℕ → X) := (∀ i, i < n → A.cap < f i) ∧
  ∀ ⦃i j⦄, i < j → j < n → f i < f j

theorem reflect {f : ℕ → X} {u : X} {a : ℕ} (h : A.Good n f) (hc : c < n)
    (b : ∀ i, i < n → f i < u) (ctrl : A.Edge k a (f c) u) :
    ∃ g, A.Good n g ∧ (∀ i, i < n → g i < f c) ∧ (∀ i, i < c → g i = f i) ∧
      (∀ i j t, i < n → j < n → A.Edge k t (f i) (f j) → A.Edge k t (g i) (g j)) ∧
      ∀ i t, i < n → t < a → A.Edge k t (f i) u → A.Edge k t (g i) (f c) := by
  let N := k+6
  let d (i : Fin (N+1)) := if i.val < N then A.label k i.val else A.cap
  have ds : StrictMono d := by
    intro i j l
    have : i.val < j.val := l
    simp only [d,if_pos (show i.val < N by omega)]
    split
    · exact A.inc _ this
    exact A.high _ _
  have dl (i) : d i ≤ A.cap := by unfold d; split; exact (A.high _ _).le; exact le_rfl
  let F := Fin.append d (fun i : Fin n => f i)
  let ix (i) := Fin.natAdd (N+1) (i : Fin n)
  have fs : StrictMono F := append_strict ds (fun _ j l => h.2 l j.isLt)
    (fun i j => (dl i).trans_lt (h.1 _ j.isLt))
  have right (i) : F (ix i) = f i.val := Fin.append_right ..
  have bd (i) : F i < u := by
    cases i using Fin.addCases with
    | left i => exact (Fin.append_left d _ i).trans_lt ((dl i).trans_lt ((h.1 c hc).trans (b c hc)))
    | right j => exact (right j).trans_lt (b _ j.isLt)
  let C := ix ⟨c,hc⟩
  have ec : F C = f c := right _
  obtain ⟨G,m,s,t,keep,send⟩ := A.W.reflect F C fs bd
    (show A.W.R 0 (axis 0 (A.label k a)) (F C) u by rw [ec]; exact ctrl.2)
  rw [ec] at s send
  have frozen (i : Fin (N+1)) : G (i.castAdd n) = d i :=
    (t _ (show i.val < N+1+c by omega)).trans (Fin.append_left ..)
  let g (i : ℕ) := if hi : i < n then G (ix ⟨i,hi⟩) else u
  have read (i) (hi : i < n) : g i = G (ix ⟨i,hi⟩) := dif_pos hi
  have key (v : Fin N) (H : Fin (N+1+n) → X) (l : ∀ i, H (Fin.castAdd n i) = d i) :
      OmegaY.Keys.eval (axisTerm 0 (v.castSucc.castAdd n)) H = axis 0 (A.label k v) := by
    rw [axis_eq,l]; simp [d,v.isLt]
  have left (i : Fin (N+1)) : F (i.castAdd n) = d i := Fin.append_left ..
  refine ⟨g,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i hi
    rw [read i hi,← show G ((Fin.last N).castAdd n) = A.cap by rw [frozen]; simp [d]]
    exact m (show N < N+1+i by omega)
  · intro i j ij jn
    rw [read j jn,read i (ij.trans jn)]
    exact m (Nat.add_lt_add_left ij _)
  · intro i hi; rw [read i hi]; exact s _
  · intro i hi; rw [read i (hi.trans hc)]; exact (t _ (Nat.add_lt_add_left hi (N+1))).trans (right _)
  · rintro i j v hi hj ⟨hv,e⟩
    have w := keep 0 (axisTerm 0 ((⟨v,hv⟩ : Fin N).castSucc.castAdd n)) (ix ⟨i,hi⟩) (ix ⟨j,hj⟩)
    rw [key _ F left,key _ G frozen,right,right] at w
    rw [read i hi,read j hj]; exact ⟨hv,w e⟩
  rintro i v hi l ⟨hv,e⟩
  have w := send 0 (axisTerm 0 ((⟨v,hv⟩ : Fin N).castSucc.castAdd n)) (ix ⟨i,hi⟩)
  rw [key _ F left,key _ G frozen,right] at w
  rw [read i hi]; exact ⟨hv,w (.inr ⟨rfl,headKey_lt (A.inc k l) _ _⟩) e⟩
end Axis
end R5KPriceRanks
