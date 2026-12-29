import R5KUBCompact

/-! 有限排名表用输入边的限步正证书，输出边由本原递归关系直接检验。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace R5KUB
open OneY.PairPTO OneY.PairPTO.ACA Calibration Geo Second Transfer PlanLanguage
open R5KClosure (len digit left_pr digit_pr agree_pr bounded)
open Nat.Partrec (Code)
open scoped Classical

variable {k b e : ℕ}

def seen (k i j n : ℕ) := Code.evaln n (Denumerable.ofNat Code k) (Nat.pair i j) = some 1

def Extend (k b x y : ℕ) := len y < len x ∧ (∀ i < len y, digit x i = digit y i) ∧
  ∀ i < len x, ∀ j < len x, ¬seen k i j (len x) ∨ standard b (digit x i) (digit x j)

theorem effective (k : ℕ) (d : PrimrecRel (standard b)) : PrimrecRel (Extend k b) := by
  apply (Primrec.nat_lt.comp (left_pr Primrec.snd) (left_pr Primrec.fst)).and
  apply (agree_pr Primrec.fst Primrec.snd (left_pr Primrec.snd)).and
  apply bounded (left_pr Primrec.fst)
  apply bounded (left_pr (Primrec.fst.comp Primrec.snd))
  have x : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have i : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) := Primrec.fst.comp Primrec.snd
  exact (standard_test.comp (((Primrec.const k).pair (i.pair Primrec.fst)).pair (left_pr x))).not.or
    (d.comp (digit_pr x i) (digit_pr x Primrec.fst))

theorem extend_trans {x y z : ℕ} (a : Extend k b x y) (c : Extend k b y z) : Extend k b x z :=
  ⟨c.1.trans a.1,fun i h => (a.2.1 i (h.trans c.1)).trans (c.2.1 i h),a.2.2⟩

theorem maps_tall {f : ℕ → ℕ} (d : ∀ i j, standard k i j → standard b (f i) (f j)) :
    Tall (Extend k b) := by
  let R := RawModel.standardModel
  have code (n : ℕ) : ∃ x, len x = n ∧ ∀ i < n, digit x i = f i := by
    obtain ⟨z,h⟩ := R.M.collect (f:=f) trivial n
    refine ⟨R.pair n z,R.left_pair _ _,fun i u => ?_⟩
    change R.lookup (R.pair (R.right (R.pair n z)) i) = _
    rw [R.right_pair,R.get,h i u]
  choose g l u using code
  apply tall_of_chain (g:=g)
  intro n
  refine ⟨by rw [l,l]; omega,?_,?_⟩
  · rw [l]
    exact fun i h => (u _ _ (by omega)).trans (u _ _ h).symm
  rw [l]
  intro i a j c
  rw [u _ _ a,u _ _ c]
  exact or_iff_not_imp_left.mpr fun t => d i j ⟨_,not_not.mp t⟩

variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} {Y : N → Prop}

structure Laws (R : RawModel W) (e k b : ℕ) : Prop where
  trans : ∀ x y z, W e x y → W e y z → W e x z
  grow : ∀ x y, W e x y → Raw.len R y < Raw.len R x
  copy : ∀ x y i, W e x y → i < Raw.len R y → Raw.digit R x i = Raw.digit R y i
  limit : ∀ i j, W k i j → ∃ t, ∀ x y, W e x y → t < Raw.len R x →
    W b (Raw.digit R x i) (Raw.digit R x j)

theorem standard_laws (a : standard e = Extend k b) : Laws RawModel.standardModel e k b := by
  constructor
  · rw [a]; exact fun _ _ _ => extend_trans
  · rw [a]; exact fun _ _ p => p.1
  · rw [a]; exact fun _ _ _ p => p.2.1 _
  rw [a]
  rintro i j ⟨m,h⟩
  change ∃ t, ∀ x y, Extend k b x y → t < len x → standard b (digit x i) (digit x j)
  refine ⟨max m (max i j),fun x y v l => ?_⟩
  exact (v.2.2 i (by omega) j (by omega)).resolve_left (not_not.mpr
    (Code.evaln_mono (by omega : m ≤ len x) h))

open Term
open R5KClosure.Laws (test eqt d)

def rise (e : ℕ) := arr (test e (v 0) (v 1)) (R5KClosure.Laws.lt (app 0 (v 1)) (app 0 (v 0)))
def keep (e : ℕ) := arr (test e (v 0) (v 1)) (arr (R5KClosure.Laws.lt (v 2) (app 0 (v 1)))
  (eqt (d (v 0) (v 2)) (d (v 1) (v 2))))
def eventually (e k b : ℕ) := arr (test k (v 0) (v 1)) (.ex 2 (all' 3 (all' 4
  (arr (test e (v 3) (v 4)) (arr (R5KClosure.Laws.lt (v 2) (app 0 (v 3)))
    (test b (d (v 3) (v 0)) (d (v 3) (v 1))))))))

open R5KClosure (env fits fit_nat chart ops Fits)
variable (R : RawModel W) (p : Fits R) (ρ : ℕ → N)
include p in
theorem rise_real : (rise e).Real W Y ρ ↔
    (W e (ρ 0) (ρ 1) → Raw.len R (ρ 1) < Raw.len R (ρ 0)) := by
  simp only [rise,R5KClosure.Laws.lt,test,real_arr,real_atom (chart R p),PlanLanguage.read,Term.val,chart,ops,R.less,Raw.len]

include p in
theorem keep_real : (keep e).Real W Y ρ ↔
    (W e (ρ 0) (ρ 1) → ρ 2 < Raw.len R (ρ 1) → Raw.digit R (ρ 0) (ρ 2) = Raw.digit R (ρ 1) (ρ 2)) := by
  simp only [keep,eqt,d,R5KClosure.Laws.lt,test,real_arr,real_atom (chart R p),PlanLanguage.read,Term.val,chart,ops,R.less,Raw.len,Raw.digit]

include p in
theorem eventually_real : (eventually e k b).Real W Y ρ ↔
    (W k (ρ 0) (ρ 1) → ∃ t, ∀ x y, W e x y → t < Raw.len R x →
      W b (Raw.digit R x (ρ 0)) (Raw.digit R x (ρ 1))) := by
  simp (disch:=decide) only [eventually,d,R5KClosure.Laws.lt,test,real_arr,real_all,Fml.Real,real_atom (chart R p),
    PlanLanguage.read,Term.val,chart,ops,R.less,Raw.len,Raw.digit,Function.update_self,Function.update_of_ne]

theorem laws (h : Transfer standard W Y) (a : standard e = Extend k b) : Laws R e k b := by
  have t := fits h R
  have m := standard_laws a
  constructor
  · intro x y z
    have q := h.truth (arr (.rel e 0 1) (arr (.rel e 1 2) (.rel e 0 2))) (by simp [arr,Fml.Pure])
      (fun σ => (real_arr ..).mpr fun l => (real_arr ..).mpr (m.trans (σ 0) (σ 1) (σ 2) l))
      (env x y z)
    simpa [real_arr,Fml.Real,env] using q
  · intro x y
    exact (rise_real R t (env x y y) (Y:=Y)).mp (h.truth _ (by simp [rise,R5KClosure.Laws.lt,test,arr,Fml.Pure,atom_pure])
      (fun σ => (rise_real _ fit_nat σ).mpr (m.grow _ _)) _)
  · intro x y i
    exact (keep_real R t (env x y i) (Y:=Y)).mp (h.truth _ (by simp [keep,eqt,R5KClosure.Laws.lt,test,arr,Fml.Pure,atom_pure])
      (fun σ => (keep_real _ fit_nat σ).mpr (m.copy _ _ _)) _)
  intro i j
  exact (eventually_real R t (env i j j) (Y:=Y)).mp (h.truth _
    (by simp [eventually,test,R5KClosure.Laws.lt,all',arr,Fml.Pure,atom_pure])
    (fun σ => (eventually_real _ fit_nat σ).mpr (m.limit _ _)) _)

end R5KUB
