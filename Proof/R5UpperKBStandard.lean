import R5UpperKBMachine

/-! 同一程序在标准数上恰为原树比较。 -/
set_option autoImplicit false
namespace R5UpperKB.Machine
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OmegaY.PTO.Gap
open Geo R5AdmissibleRoot
noncomputable section
variable {c : Checker} (D : Parts c)
local notation "M" => RawModel.standardModel
local notation "word" => R5AdmissibleRoot.read

theorem len_std (x : ℕ) : Len D M x = (word x).length := D.length.std x

theorem dig_std (x i : ℕ) : Dig M D x i = (word x).getD i 0 := by
  change D.word.val M (Nat.pair x i) = _
  rw [D.word.std,symbol,Nat.unpair_pair]

theorem pass_std (h : ℕ) : Pass M D h ↔ accepts c h := by
  change standard (indexOf D.head.code) h.unpair.1 h.unpair.2 ↔ _
  rw [std_test,Nat.pair_unpair]

theorem yes_std (e x y t : ℕ) : Yes M D e x y t ↔ yes e x y t := by
  change standard (indexOf D.fuel.code) (Nat.pair e (Nat.pair x y)) t ↔ _
  simp only [std_test,bounded,Nat.unpair_pair]

theorem dom_std (h x t : ℕ) : Dom M D h x t ↔ member h x t := by
  change tag h = 0 ∨ (∃ d, d < tag h ∧ tag h = d+1 ∧ Yes M D d x x t) ↔ _
  unfold member
  simp only [yes_std]
  cases tag h with
  | zero => simp
  | succ k => simp

theorem cert_std (h x y t : ℕ) : Cert M D h x y t ↔ cert h x y t := by
  rw [Cert,dom_std,dom_std,yes_std]
  rfl

theorem letters (h y : ℕ) (u : List ℕ) (v : (tree c).valid (atEnd h y) u)
    (i : ℕ) (m : i+1 < u.length) : cert h (u.getD (i+1) 0).unpair.1
      (u.getD i 0).unpair.1 (u.getD (i+1) 0).unpair.2 := by
  induction u generalizing y i with
  | nil => simp at m
  | cons a u ih =>
    have q : (tree c).valid (atEnd h a.unpair.1) u := v.2
    cases i with
    | succ i => exact ih _ q i (Nat.lt_of_succ_lt_succ m)
    | zero =>
      cases u with
      | nil => simp at m
      | cons b u =>
        have p : enabled c (atEnd h a.unpair.1) b := q.1
        simpa [enabled,atEnd] using p

theorem guard_std (x : ℕ) : Guard M D x ↔ good c x := by
  have test : (M).run D.node.code x (M).one ↔ good c x := by
    change 1 ∈ D.node.code.eval x ↔ _
    rw [D.node.eval,Part.mem_some_iff]
    split <;> simp_all
  refine ⟨fun h => test.mp h.1,fun h => ⟨test.mpr h,?_⟩⟩
  simp only [len_std,dig_std,pass_std,cert_std]
  unfold good valid at h
  generalize word x = l at *
  cases l with
  | nil => exact ⟨fun n => (Nat.not_lt_zero _ n).elim,fun n => (Nat.not_lt_zero _ n).elim,fun _ n => (Nat.not_lt_zero _ n).elim⟩
  | cons a u =>
    have p : enabled c root a := h.1
    have e : accepts c a := by simpa [enabled,root] using p
    refine ⟨fun _ => e,?_,?_⟩
    · intro k
      cases u with
      | nil => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ k)).elim
      | cons y u =>
        cases u with
        | nil => exact (Nat.lt_irrefl 2 k).elim
        | cons b u =>
          have p : enabled c (atEnd a y) b := h.2.2.1
          change cert a b.unpair.1 y b.unpair.2
          simpa [enabled,atEnd] using p
    intro i _ t
    cases u with
    | nil => exact (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ t)).elim
    | cons y u => exact letters a y u h.2.2 i (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ t))

def Before (u v : List ℕ) :=
  (∃ k, k < u.length ∧ k < v.length ∧ (∀ i, i < k → u.getD i 0 = v.getD i 0) ∧
    u.getD k 0 < v.getD k 0) ∨
  ((∀ i, i < v.length → u.getD i 0 = v.getD i 0) ∧ v.length < u.length)

theorem before (u v : List ℕ) (p : KB.Before u v) : Before u v := by
  induction u generalizing v with
  | nil => exact p.elim
  | cons a u ih =>
    cases v with
    | nil => exact .inr ⟨fun _ e => (Nat.not_lt_zero _ e).elim,Nat.zero_lt_succ _⟩
    | cons b v =>
      rcases p with t|⟨rfl,t⟩
      · exact .inl ⟨0,Nat.zero_lt_succ _,Nat.zero_lt_succ _,fun _ h => (Nat.not_lt_zero _ h).elim,t⟩
      have lift (k : ℕ) (e : ∀ i, i < k → u.getD i 0 = v.getD i 0) :
          ∀ i, i < k+1 → (a::u).getD i 0 = (a::v).getD i 0 := by
        rintro (_|i) h
        · rfl
        exact e _ (Nat.lt_of_succ_lt_succ h)
      rcases ih v t with ⟨k,m,n,e,l⟩|⟨e,l⟩
      · exact .inl ⟨k+1,Nat.succ_lt_succ m,Nat.succ_lt_succ n,lift _ e,l⟩
      exact .inr ⟨lift _ e,Nat.succ_lt_succ l⟩

theorem forward (x y : ℕ) (p : earlier c x y) : Cmp M D x y := by
  simp only [Cmp,GuardKB.Lt,guard_std,len_std,dig_std]
  rcases p with h|⟨a,b,e⟩
  · exact .inl h
  exact .inr ⟨a,b,(before _ _ e).imp_right (fun t => ⟨t.1,.inl t.2⟩)⟩

theorem cmp_std (x y : ℕ) : Cmp M D x y ↔ earlier c x y := by
  refine ⟨fun h => ?_,forward D _ _⟩
  have o := linear M D
  have n : x ≠ y := fun e => o.irrefl _ (e ▸ h)
  have a : ¬earlier c y x := fun v => o.irrefl _ (o.trans _ _ _ h (forward D _ _ v))
  by_cases u : good c x <;> by_cases v : good c y
  · rcases KB.Before.trichotomy (word x) (word y) with l|l|l
    · exact .inr ⟨u,v,l⟩
    · apply False.elim; apply n
      simpa only [R5AdmissibleRoot.read,Denumerable.encode_ofNat] using congrArg Encodable.encode l
    exact (a (.inr ⟨v,u,l⟩)).elim
  · exact (a (.inl ⟨v,.inl u⟩)).elim
  · exact .inl ⟨u,.inl v⟩
  exact .inl ⟨u,.inr (lt_of_le_of_ne (le_of_not_gt fun l => a (.inl ⟨v,.inr l⟩)) n)⟩

def implementation : Implementation c :=
  ⟨(uniform D).choose,(uniform D).choose_spec.1,fun x y => by
    rw [(uniform D).choose_spec.2.1,cmp_std]⟩

theorem same {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W) :
    W (indexOf (implementation D).index) = Cmp R D := (uniform D).choose_spec.2.2 R

end
end R5UpperKB.Machine
