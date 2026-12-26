import R5TRSplitReturn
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

def weight (n : ℕ) : ℤ := if n = 0 then -1 else 1
def level (l : List ℕ) := (l.map weight).sum
@[simp] theorem levelCat (l r : List ℕ) : level (l ++ r) = level l + level r := by
  simp [level]
@[simp] theorem levelCons (n : ℕ) (l : List ℕ) : level (n :: l) = weight n + level l := by
  simp [level]
@[simp] theorem levelEmpty : level [] = 0 := rfl

def Balanced (l : List ℕ) := level l = 0 ∧ ∀ k, 0 ≤ level (l.take k)

theorem join {a b : List ℕ} {n : ℕ} (u : Balanced a) (v : Balanced b) (p : n ≠ 0) :
    Balanced (a ++ n :: b ++ [0]) := by
  rw [List.append_assoc]
  have w : weight n = 1 := if_neg p
  refine ⟨by simp [u.1,v.1,weight,p],fun k => ?_⟩
  rcases le_or_gt k a.length with h|h
  · rw [List.take_append_of_le_length h]; exact u.2 _
  rw [List.take_append,List.take_of_length_le h.le,levelCat,u.1,zero_add]
  by_cases d : k-a.length ≤ (n::b).length
  · rw [List.take_append_of_le_length d]
    obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (show k-a.length ≠ 0 by omega)
    rw [e,List.take_succ_cons,levelCons,w]
    have := v.2 j
    omega
  rw [List.take_of_length_le (by simp at d ⊢; omega)]
  simp [weight,p,v.1]

theorem balance (n : ℕ) : Balanced (tapes n).1 ∧ Balanced (tapes n).2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [tapes_zero,Balanced]
    | succ j =>
      rw [tapes_step]
      have a := ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le j))
      have b := ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le j))
      have c := ih _ (Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le j)))
      exact ⟨join a.1 b.2 (by decide : 1 ≠ 0),join a.2 c.1 (Nat.succ_ne_zero _)⟩


def segment (c : Column) := 1 :: (tapes (encode c)).2 ++ [0]

theorem segmentLevel (c : Column) : level (segment c) = 0 ∧
    ∀ k, 0 < k → k < (segment c).length → 0 < level ((segment c).take k) := by
  have v := (balance (encode c)).2
  refine ⟨by simp [segment,v.1,weight],?_⟩
  rintro (_|j) p q
  · omega
  unfold segment at q ⊢
  rw [List.take_append_of_le_length (by simp at q ⊢; omega),List.take_succ_cons,levelCons]
  exact add_pos_of_pos_of_nonneg (by decide) (v.2 j)

def Match (a b : List ℕ) (k : ℕ) := ∀ i, i < k → (a[i]?.getD 0 = 0 ↔ b[i]?.getD 0 = 0)

theorem matchSum {a b : List ℕ} {k : ℕ} (h : Match a b k) (ha : k ≤ a.length)
    (hb : k ≤ b.length) : level (a.take k) = level (b.take k) := by
  apply congrArg List.sum
  refine List.ext_getElem (by simp [Nat.min_eq_left ha,Nat.min_eq_left hb]) ?_
  intro i u v
  have lt : i < k := by simp at u; exact u.1
  have t := h i lt
  simp only [List.getElem?_eq_getElem (lt.trans_le ha),List.getElem?_eq_getElem (lt.trans_le hb),
    Option.getD_some] at t
  simp only [List.getElem_map,List.getElem_take,weight,t]

theorem noLonger {a b : Column} {u v : List ℕ} (h : Match (segment a ++ u) (segment b ++ v)
    (segment b).length) : (segment a).length ≤ (segment b).length := by
  by_contra! e
  have eq := matchSum h (by simp; omega) (by simp)
  rw [List.take_append_of_le_length le_rfl,List.take_append_of_le_length e.le,List.take_length,
    (segmentLevel b).1] at eq
  exact ((segmentLevel a).2 _ (by simp [segment]) e).ne eq.symm

theorem parse {cs ds : List Column} {t : ℕ} (lt : t ≤ cs.length)
    (h : Match (flat cs) (flat ds) (flat (cs.take t)).length) :
    t ≤ ds.length ∧ (flat (cs.take t)).length = (flat (ds.take t)).length := by
  induction t generalizing cs ds with
  | zero => simp
  | succ t ih =>
    cases cs with
    | nil => simp at lt
    | cons a cs =>
      simp only [List.take_succ_cons] at h ⊢
      have e (x xs) : flat (x::xs) = segment x ++ flat xs := rfl
      rw [e,e,List.length_append] at h
      cases ds with
      | nil => exact absurd ((h 0 (by simp [segment])).mpr rfl) (by exact Nat.one_ne_zero)
      | cons b ds =>
        rw [e] at h
        have l := noLonger (a:=b) (b:=a) (u:=flat ds) (v:=flat cs)
          (fun i p => (h i (by omega)).symm)
        have k := noLonger (a:=a) (b:=b) (u:=flat cs) (v:=flat ds) (fun i p => h i (by omega))
        have same := le_antisymm k l
        have r : Match (flat cs) (flat ds) (flat (cs.take t)).length := by
          intro i p
          have u := h ((segment a).length+i) (by omega)
          rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,same,
            List.getElem?_append_right (by omega),Nat.add_sub_cancel_left] at u
          exact u
        obtain ⟨m,n⟩ := ih (by simpa using lt) r
        rw [List.take_succ_cons,e,e,List.length_append,List.length_append,n,same]
        exact ⟨Nat.succ_le_succ m,rfl⟩
end
end R5TRNeighbors
