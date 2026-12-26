import R5TranslateNumberActual
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateEval
open OneY.PairPTO OneY.PairPTO.ACA R5UpperTranslation R5UpperKB.Machine
open R5TranslateVerified (twice twice_zero twice_succ pr_twice plainProg Plain)
open Raw (PR PRPred Func Pred)
open Nat.Partrec (Code)
open scoped Classical
noncomputable section
local notation "M" => RawModel.standardModel
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
open R5TranslateLeaves (T B)

theorem term_fn (a : T) : Geo.Fn R.M (a.get R) := by
  obtain ⟨c,_,h⟩ := a.pr
  apply R.M.graph
  intro f g u v
  exact (R.run_def c u v).of_eq fun i => (R.run_iff (h R (f i))).trans eq_comm

theorem sub_fn {f : α → α} (a : T) (h : Geo.Fn R.M f) :
    Geo.Fn R.M (fun i => a.get R (f i)) := (Geo.Fn.comp (term_fn R a) h)

def loop (a b : T) : T :=
  let c := a.pr.choose
  let d := b.pr.choose
  let ns : Calibration.NoSearch (.prec c d) := ⟨a.pr.choose_spec.1,b.pr.choose_spec.1⟩
  ⟨fun r z => (r.total _ ns z).choose,_,ns,fun r z => (r.total _ ns z).choose_spec⟩

def iter (a b : T) (x i : α) := (loop a b).get R (R.pair x i)

theorem iter_zero (a b : T) (x : α) : iter R a b x R.zero = a.get R x :=
  R.functional (.prec a.pr.choose b.pr.choose) _ _ _
    (R.total (.prec a.pr.choose b.pr.choose) ⟨a.pr.choose_spec.1,b.pr.choose_spec.1⟩ _).choose_spec
    ((R.prec_zero _ _ _ _).mpr (a.pr.choose_spec.2 R x))

theorem iter_step (a b : T) (x i : α) : iter R a b x (R.S i) =
    b.get R (R.pair x (R.pair i (iter R a b x i))) :=
  R.functional (.prec a.pr.choose b.pr.choose) _ _ _
    (R.total (.prec a.pr.choose b.pr.choose) ⟨a.pr.choose_spec.1,b.pr.choose_spec.1⟩ _).choose_spec
    ((R.prec_succ _ _ _ _ _).mpr ⟨iter R a b x i,
       (R.total (.prec a.pr.choose b.pr.choose) ⟨a.pr.choose_spec.1,b.pr.choose_spec.1⟩ _).choose_spec,b.pr.choose_spec.2 R _⟩)

def condV (p : Prop) (x y : α) := if p then x else y

theorem pr_if {p : Pred} {f g : Func} (hp : PRPred p) (hf : PR f) (hg : PR g) :
    PR (fun r x => condV (p r x) (f r x) (g r x)) := by
  obtain ⟨c,h,k⟩ := hp
  let b : T := ⟨fun r x => f r (r.left x),hf.comp PR.id.left⟩
  let a : T := ⟨g,hg⟩
  obtain ⟨d,nd,v⟩ := (loop a b).pr
  refine ⟨.comp d (.pair .id (Raw.bit c)),⟨nd,⟨trivial,trivial⟩,Raw.bit_noSearch h⟩,?_⟩
  intro N _ _ V r x
  have ix : r.run .id x x := by
    rw [← r.pair_unpair x]; exact r.pair_eval (r.left_eval _ _) (r.right_eval _ _)
  have q := (r.bit_iff c h x).trans (k r x)
  dsimp only
  unfold condV
  split
  · next u =>
    apply (r.comp_eval (r.pair_eval ix (q.mpr u))).mpr
    have e := iter_step r a b x r.zero
    simp only [b,r.left_pair] at e
    rw [← e]; exact v r _
  · next u =>
    apply (r.comp_eval (r.pair_eval ix ((r.bit_output c h x).resolve_right (mt q.mp u)))).mpr
    have e := iter_zero r a b x
    change r.run d _ (a.get r x)
    rw [← e]; exact v r _

theorem base (x : α) : R.zero ≤ x := by rw [R.z]; exact R.M.zero x

theorem ltS (x : α) : x < R.S x := by rw [R.s]; exact R.M.lt_next _
theorem nz (x : α) : R.S x ≠ R.zero := ((base R x).trans_lt (ltS R _)).ne'
theorem succ_le {x y : α} : R.S x ≤ y ↔ x < y := by rw [R.s,R.M.next]
theorem lt_succ {x y : α} : x < R.S y ↔ x ≤ y := by rw [R.s,R.M.lt_next_iff]
theorem prev (x : α) : x = R.zero ∨ ∃ i, x = R.S i := by
  have h : Geo.Ad R.M (fun q => q ≠ R.zero → ∃ i, q = R.S i) := by
    rw [R.s]
    exact (R.M.idFn.eq (R.M.K _)).neg.imp (R.M.ex (p:=fun q i => q = R.M.S i)
      fun a b => a.eq b.succ)
  exact or_iff_not_imp_left.mpr (R.M.ind h (fun e => (e R.z.symm).elim)
    (fun i _ _ => ⟨i,by rw [R.s]⟩) x)

theorem ti {p : α → Prop} (h : Geo.Ad R.M p) (step : ∀ a, (∀ i, i < a → p i) → p a) : ∀ a, p a := by
  intro a
  by_contra u
  obtain ⟨i,v,w⟩ := R.M.least h.neg ⟨a,u⟩
  exact v (step i (fun j l => Classical.byContradiction fun q => (not_le.mpr l) (w j q)))

def previous : T := loop (T.lit 0) T.id.r.l
def pred (x : α) := previous.get R (R.pair R.zero x)
theorem pred_step (x : α) : pred R (R.S x) = x := by
  change iter R (T.lit 0) T.id.r.l R.zero (R.S x) = x
  rw [iter_step]; simp only [T.r,T.l,T.id,R.right_pair,R.left_pair]

def skipStep : T :=
  ⟨fun r z => condV (r.left z < r.left (r.right z)) (r.S (r.right (r.right z))) r.zero,
    pr_if (PR.id.left.lt PR.id.right.left) PR.id.right.right.succ PR.zero⟩
def skip (n i : α) := iter R (T.lit 0) skipStep i n

def tail (v k : α) := iter R T.id T.id.r.r.r v k

theorem tail_add (v k : α) : tail R v (R.S k) = R.right (tail R v k) := by
  simp only [tail,iter_step,T.id,T.r,R.right_pair]

theorem tail_cons (v k y : α) : tail R (R.pair y v) (R.S k) = tail R v k := by
  have h (w : α) : Geo.Fn R.M (tail R w) := by
    unfold tail iter
    rw [R.p]
    exact sub_fn R _ ((R.M.K _).pair R.M.idFn)
  have u : Geo.Fn R.M (fun j => R.S j) := by rw [R.s]; exact R.M.idFn.succ
  refine R.M.ind (((h _).comp u).eq (h v)) ?_ ?_ k
  · rw [← R.z,tail_add,tail,tail,iter_zero,iter_zero]; exact R.right_pair _ _
  intro j ih; rw [← R.s,tail_add,ih,tail_add]

def read (v n i : α) := R.left (tail R v (skip R n i))

theorem read_new (v y n : α) : read R (R.pair y v) (R.S n) n = y := by
  simp only [read,skip,iter_step,skipStep,condV,R.left_pair,R.right_pair,lt_self_iff_false,↓reduceIte]
  rw [tail,iter_zero]; exact R.left_pair _ _

theorem read_old {i n : α} (h : i < n) (v y : α) :
    read R (R.pair y v) (R.S n) i = read R v n i := by
  simp only [read,skip,iter_step,skipStep,condV,R.left_pair,R.right_pair,h,↓reduceIte,tail_cons]

theorem pr_read {a b c : Func} (x : PR a) (y : PR b) (z : PR c) :
    PR (fun r j => read r (a r j) (b r j) (c r j)) :=
  ((loop T.id T.id.r.r.r).pr.comp (x.pair ((loop (T.lit 0) skipStep).pr.comp (z.pair y)))).left

def vector (a : T) : T := loop (T.lit 0) (a.pair T.id.r.r)

def vec (a : T) (x n : α) := (vector a).get R (R.pair x n)

theorem vec_step (a : T) (x n : α) : vec R a x (R.S n) =
    R.pair (a.get R (R.pair x (R.pair n (vec R a x n)))) (vec R a x n) := by
  change iter R (T.lit 0) (a.pair T.id.r.r) x (R.S n) = _
  rw [iter_step]; simp only [T.pair,T.r,T.id,R.right_pair]; rfl

theorem slot (a : T) (x i n : α) (h : i < n) : read R (vec R a x n) n i =
    a.get R (R.pair x (R.pair i (vec R a x i))) := by
  have d : Geo.Fn R.M (fun j => read R (vec R a x j) j i) := by
    let t : T := ⟨fun r z => read r (vec r a (r.left z) (r.left (r.right z)))
      (r.left (r.right z)) (r.right (r.right z)),pr_read
        ((vector a).pr.comp (PR.id.left.pair PR.id.right.left)) PR.id.right.left PR.id.right.right⟩
    have e := sub_fn R t ((R.M.K x).pair (R.M.idFn.pair (R.M.K i)))
    simp only [t,← R.p,R.left_pair,R.right_pair] at e
    exact e
  refine R.M.ind (((R.M.K i).lt R.M.idFn).imp (d.eq (R.M.K _))) ?_ ?_ n h
  · exact fun e => (not_lt.mpr (R.M.zero _) e).elim
  intro j ih l
  rw [← R.s,vec_step]
  rcases R.M.cleave l with u|rfl
  · rw [read_old R u]; exact ih u
  exact read_new R _ _ _

end
end R5TranslateEval
