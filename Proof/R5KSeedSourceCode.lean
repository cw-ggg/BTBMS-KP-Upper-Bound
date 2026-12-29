import R5KFairOrdinaryAddress

/-! 同一比较程序下的分块。域程序逐行核对双向比较，允许解释器为部分程序。 -/
set_option autoImplicit false
noncomputable section
namespace R5KSeedSource
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration Geo OmegaY.PTO
open Nat.Partrec (Code)

def tag (t : ℕ) (c : Code) := Nat.pair t (indexOf c)

theorem machine_exists : ∃ u : Code, ∀ (t : ℕ) (c : Code) (x : ℕ),
    u.eval (Nat.pair (tag t c) x) = c.eval x := by
  have h := Code.eval_part.comp ((Primrec.ofNat Code).to_comp.comp
    (Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.unpair))))
    (Computable.snd.comp Computable.unpair)
  obtain ⟨u,e⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h)
  exact ⟨u,fun t c x => by rw [e]; simp [tag,indexOf]⟩

def machine : Code := machine_exists.choose

def agree (c d : Code) : Code := .comp (Raw.runCode c) (.pair .id d)
def both (c d : Code) : Code := agree (.pair c d) (.pair (.const 1) (.const 1))
def verify (c : Code) : Code := .prec (.const 1) (both (.comp .right .right) (Raw.extend c))

variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

theorem identity_run (x : N) : R.run .id x x := by
  exact (R.pair_eq _ _ _ _).mpr ⟨_,_,(R.left_eq _ _).mpr rfl,(R.right_eq _ _).mpr rfl,
    (R.pair_unpair _).symm⟩

theorem agree_iff (c d : Code) (x : N) : R.run (agree c d) x R.one ↔
    ∃ v, R.run c x v ∧ R.run d x v := by
  have a (u : N) : R.run (Raw.runCode c) (R.pair x u) R.one ↔ R.run c x u :=
    (R.test _ _ _).symm.trans (R.graph _ _ _)
  rw [agree,R.comp_eq]
  constructor
  · rintro ⟨z,h,k⟩
    obtain ⟨i,v,f,g,rfl⟩ := (R.pair_eq ..).mp h
    obtain rfl := (R.run_iff (identity_run R x)).mp f
    exact ⟨v,(a v).mp k,g⟩
  exact fun ⟨v,h,k⟩ => ⟨_,R.pair_eval (identity_run R x) k,(a v).mpr h⟩

theorem both_iff (c d : Code) (x : N) : R.run (both c d) x R.one ↔
    R.run c x R.one ∧ R.run d x R.one := by
  rw [both,agree_iff]
  constructor
  · rintro ⟨v,h,k⟩
    obtain rfl := (R.run_iff (R.pair_eval (R.one_eval x) (R.one_eval x))).mp k
    obtain ⟨i,j,a,b,e⟩ := (R.pair_eq ..).mp h
    have l : R.one = i := by simpa only [R.left_pair] using congrArg R.left e
    have r : R.one = j := by simpa only [R.right_pair] using congrArg R.right e
    exact ⟨l.symm ▸ a,r.symm ▸ b⟩
  exact fun ⟨a,b⟩ => ⟨_,R.pair_eval a b,R.pair_eval (R.one_eval x) (R.one_eval x)⟩

/-- 以下有界归纳改编自上游 RawCombinators.allBound_iff，保留部分运算的定义要求。 -/
theorem verify_step (c : Code) (x n : N) :
    R.run (verify c) (R.pair x (R.S n)) R.one ↔
    R.run (verify c) (R.pair x n) R.one ∧ R.run c (R.pair x n) R.one := by
  have a (u : N) : R.run (Raw.extend c) (R.pair x (R.pair n u)) R.one ↔
      R.run c (R.pair x n) R.one :=
    R.comp_eval (R.pair_eval (R.left_eval _ _) ((R.comp_eval (R.right_eval _ _)).mpr
      (R.left_eval _ _)))
  have b (u : N) : R.run (.comp .right .right) (R.pair x (R.pair n u)) R.one ↔
      R.one = u := (R.comp_eval (R.right_eval x (R.pair n u))).trans
        (R.run_iff (R.right_eval n u))
  unfold verify
  rw [R.prec_succ]
  simp only [both_iff,a,b]
  constructor
  · rintro ⟨u,h,e,f⟩
    exact ⟨e.symm ▸ h,f⟩
  · exact fun ⟨h,f⟩ => ⟨_,h,rfl,f⟩

theorem verify_iff (c : Code) (x n : N) :
    R.run (verify c) (R.pair x n) R.one ↔
      ∀ i, i < n → R.run c (R.pair x i) R.one := by
  let l := fun i => R.run (verify c) (R.pair x i) R.one
  let r := fun i => ∀ j, j < i → R.run c (R.pair x j) R.one
  have dl : Ad R.M l := by
    unfold l
    rw [R.p]
    exact R.run_def _ ((R.M.K x).pair R.M.idFn) (R.M.K R.one)
  have dr : Ad R.M r := by
    unfold r
    rw [R.p]
    exact R.M.all (p := fun i j => j < i → R.run c (R.M.pair x j) R.one)
      (fun f g => (g.lt f).imp (R.run_def _ ((R.M.K x).pair g) (R.M.K R.one)))
  have di : Ad R.M (fun i => l i ↔ r i) :=
    ((dl.imp dr).and (dr.imp dl)).of_eq fun _ => iff_iff_implies_and_implies.symm
  refine R.M.ind di ?_ ?_ n
  · refine iff_of_true ?_ (fun j h => False.elim (not_lt_of_ge (R.M.zero j) h))
    unfold l verify
    rw [← R.z,R.prec_zero]
    exact R.one_eval _
  · intro i ih
    have g := verify_step R c x i
    rw [R.s] at g
    exact g.trans ((and_congr_left' ih).trans
      ⟨fun ⟨u,v⟩ j h => (R.M.cleave h).elim (u j) (fun e => e.symm ▸ v),
        fun h => ⟨fun j hj => h j (hj.trans (R.M.lt_next i)),h i (R.M.lt_next i)⟩⟩)

end R5KSeedSource
