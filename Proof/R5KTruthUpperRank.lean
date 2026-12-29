import R5KTruthUpperTree

/-! 固定标准证明头的尾树与有限多头的秩预算。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace R5KTruthUpper
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.ACA Calibration Second Ordinal OmegaY.PTO.Gap
open R5AdmissibleDomain (S sizeS low)
open R5AdmissibleRoot (accepts edge cert cert_iff valid)
open R5UpperChecker (checker)
open R5KClosure (lab left_pr right_pr tree len digit)
open R5UpperKB.Machine (letters before)
open scoped Classical Ordinal

abbrev O := Ordinal.{0}

theorem growth {Q : Declared.Order} (p : derives S Q) : ω ^ Q.otp < sizeS := by
  let B := Q.full
  letI := B.wo
  letI := R5KClosure.tree_wo B.wo (R5KClosure.sound B)
  refine (opow_le_opow_right omega0_pos Q.bound).trans_lt (lt_trans ?_
    (short_tree (supported_full p) (R5KClosure.cert_pr B) (by rw [standard_order]; exact R5KClosure.sound B)
      inferInstance))
  apply R5KClosure.power
  intro a b h m
  have j : standard (indexOf B.index) a (lab b) := by rw [standard_order]; exact h
  rw [standard_index] at j
  obtain ⟨t,v⟩ := j
  exact ⟨Nat.pair a (Nat.pair t (m+1)),Nat.lt_of_succ_le ((Nat.right_le_pair _ _).trans
    (Nat.right_le_pair _ _)),by simp [lab],by simpa only [R5KClosure.cert,lab,Nat.unpair_pair] using v⟩

theorem add {a b : O} (p : a < sizeS) (q : b < sizeS) : a+b < sizeS := by
  obtain ⟨Q,v,h⟩ : ∃ Q : Declared.Order, derives S Q ∧ max a b < Q.otp := by
    by_contra! t
    exact (max_lt p q).not_ge (Fragments.upper convention t)
  have l : max a b < ω ^ Q.otp := h.trans_le (isNormal_opow one_lt_omega0).strictMono.le_apply
  exact ((isPrincipal_add_omega0_opow _) ((le_max_left ..).trans_lt l)
    ((le_max_right ..).trans_lt l)).trans (growth v)

theorem large : ω < sizeS := by
  obtain ⟨_,b,e,f,g,j⟩ := R5KFairOrdinary.addresses
  exact (le_add_self.trans b).trans_lt (e.trans_lt (f.trans (g.trans
    (j.trans_le R5TRExtraComplete.perSeed.bound))))

def Step (h x y : ℕ) := cert h (lab x) (lab y) x.unpair.2

theorem stepP (h : ℕ) : PrimrecRel (Step h) :=
  R5AdmissibleRoot.pr_cert (Primrec.const h) (left_pr Primrec.fst) (left_pr Primrec.snd) (right_pr Primrec.fst)

variable {h : ℕ} {u v : List ℕ}

theorem ordered (a : accepts checker h) : IsWellOrder ℕ (tree (Step h)) :=
  tree_order (ok h a) (fun _ _ x => (cert_iff ..).mp ⟨_,x⟩)

def fee (h : ℕ) : O := if a : accepts checker h then @type _ _ (ordered a) else 0

theorem small_fee (h) : fee h < sizeS := by
  unfold fee
  split
  · next a =>
    obtain ⟨b,e,s⟩ := supported_head a
    apply short_tree s (stepP _) _ (ordered a)
    rw [e]; exact fun _ _ x => (cert_iff ..).mp ⟨_,x⟩
  exact omega0_pos.trans large

/-- 第一个字母没有时间证书。后续的配对码原样保留。 -/
def letter (u : List ℕ) (i : ℕ) := if i = 0 then Nat.pair (u.getD i 0) 0 else u.getD i 0

theorem packable (u : List ℕ) : ∃ x, len x = u.length ∧ ∀ i < u.length, digit x i = letter u i := by
  let R := RawModel.standardModel
  obtain ⟨z,d⟩ := R.M.collect (f:=letter u) trivial u.length
  refine ⟨R.pair u.length z,R.left_pair _ _,fun i l => ?_⟩
  change R.lookup (R.pair (R.right (R.pair u.length z)) i) = _
  rw [R.right_pair,R.get,d i l]

def pack (u : List ℕ) := (packable u).choose

theorem length_eq (u) : len (pack u) = u.length := (packable u).choose_spec.1

theorem get_eq (u i) (l : i < u.length) : digit (pack u) i = letter u i :=
  (packable u).choose_spec.2 i l

theorem good (a : valid checker (h::u)) : R5KClosure.valid (Step h) (pack u) := by
  intro i l
  rw [length_eq] at l
  rw [get_eq _ _ l,get_eq _ _ (by omega)]
  cases u with
  | nil => simp at l
  | cons x u =>
    have v : (R5AdmissibleRoot.tree checker).valid (R5AdmissibleRoot.atEnd h x) u := a.2.2
    cases i with
    | zero =>
      cases u with
      | nil => simp at l
      | cons y u =>
        have p : R5AdmissibleRoot.enabled checker (R5AdmissibleRoot.atEnd h x) y := v.1
        simp [R5AdmissibleRoot.enabled,R5AdmissibleRoot.atEnd] at p
        simpa [Step,lab,letter,List.getD] using p
    | succ i =>
      exact letters h x u v i (Nat.lt_of_succ_lt_succ l)

theorem compare (a : valid checker (h::u)) (b : valid checker (h::v)) (t : KB.Before u v) :
    tree (Step h) (pack u) (pack v) := by
  refine .inr ⟨good a,good b,?_⟩
  have same (i) (l : i < u.length) (r : i < v.length) (e : u.getD i 0 = v.getD i 0) :
      digit (pack u) i = digit (pack v) i := by rw [get_eq _ _ l,get_eq _ _ r,letter,letter,e]
  simp only [length_eq]
  rcases before _ _ t with ⟨k,l,r,e,f⟩|⟨e,g⟩
  · refine .inl ⟨k,l,r,fun i j => same i (j.trans l) (j.trans r) (e i j),?_⟩
    rw [get_eq _ _ l,get_eq _ _ r,letter,letter]
    split
    · exact Nat.pair_lt_pair_left _ f
    exact f
  exact .inr ⟨fun i j => same i (j.trans g) j (e i j),.inl g⟩

end R5KTruthUpper
