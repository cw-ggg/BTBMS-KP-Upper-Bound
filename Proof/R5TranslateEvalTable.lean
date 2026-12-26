import R5TranslateEvalDecode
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

def ok (v : α) := R.pair R.one v
def miss := R.pair R.zero R.zero
def bindV (v : α) (k : α → α) := condV (R.left v = R.one) (k (R.right v)) (miss R)

theorem ok_inj {a b : α} : ok R a = ok R b ↔ a = b := by
  constructor
  · intro h; simpa only [ok,R.right_pair] using congrArg R.right h
  exact congrArg _

theorem missing (a : α) : miss R ≠ ok R a := by
  intro h
  have u := congrArg R.left h
  simp only [ok,miss,R.left_pair] at u
  exact nz R R.zero u.symm

theorem bind_iff (v y : α) (k : α → α) : bindV R v k = ok R y ↔ ∃ u, v = ok R u ∧ k u = ok R y := by
  constructor
  · unfold bindV condV
    split
    · next h => exact fun e => ⟨R.right v,by rw [ok,← h,R.pair_unpair],e⟩
    exact fun e => (missing R y e).elim
  rintro ⟨u,rfl,h⟩
  simp only [bindV,condV,ok,R.left_pair,R.right_pair,↓reduceIte]; exact h

def fetch (v t f x : α) := condV (x < f) (read R (read R v t (pred R f)) f x) (miss R)

def body (k x : α) (cur : α → α → α) (old : α → α) :=
  let a := R.left x
  let i := R.right x
  let q := parts R k
  let z := pred R (R.left q)
  let c := R.left z
  let d := R.right z
  let j := pred R i
  condV (R.left q = R.zero)
    (ok R (condV (k = num R 0) R.zero (condV (k = num R 1) (R.S x) (condV (k = num R 2) a i))))
    (condV (R.right q = num R 0)
      (bindV R (cur c x) fun u => bindV R (cur d x) fun v => ok R (R.pair u v))
    (condV (R.right q = num R 1)
      (condV (i = R.zero) (cur c a)
        (bindV R (old (R.pair a j)) fun v => cur d (R.pair a (R.pair j v))))
    (condV (R.right q = num R 2)
      (bindV R (cur d x) (cur c))
      (bindV R (cur z x) fun v => condV (v = R.zero) (ok R i) (old (R.pair a (R.S i)))))))

def cell (t k v i w x : α) :=
  body R k x (fun c => fetch R (read R v k c) t (R.S i)) (fetch R w i i)

theorem pr_pred {a : Func} (h : PR a) : PR (fun r x => pred r (a r x)) :=
  previous.pr.comp (PR.zero.pair h)

theorem pr_fetch {a b c d : Func} (h : PR a) (u : PR b) (v : PR c) (w : PR d) :
    PR (fun r i => fetch r (a r i) (b r i) (c r i) (d r i)) :=
  pr_if (w.lt v) (pr_read (pr_read h u (pr_pred v)) v w) (PR.zero.pair PR.zero)

def rawCell : Func := fun r z =>
  let a := r.left (r.left z)
  cell r (r.left a) (r.left (r.right a)) (r.right (r.right a))
    (r.left (r.right (r.left z))) (r.right (r.right (r.left z))) (r.left (r.right z))

theorem pr_cell : PR rawCell := by
  have a := PR.id.left.left
  have k := a.right.left
  have v := a.right.right
  have i := PR.id.left.right.left
  have w := PR.id.left.right.right
  have x := PR.id.right.left
  have q := decoder.pr.comp (PR.zero.pair k)
  have z := pr_pred q.left
  have j := pr_pred x.right
  have l := pr_read v k z.left
  have d := pr_read v k z.right
  have u := pr_fetch l a.left i.succ x
  have b := pr_fetch d a.left i.succ x
  have g := pr_fetch w i i (x.left.pair j)
  have s := pr_fetch (pr_read v k z) a.left i.succ x
  have n := PR.zero.pair PR.zero
  have o := PR.zero.succ
  exact pr_if (q.left.eq PR.zero)
    (o.pair (pr_if (k.eq (pr_num 0)) PR.zero (pr_if (k.eq (pr_num 1)) x.succ
      (pr_if (k.eq (pr_num 2)) x.left x.right))))
    (pr_if (q.right.eq (pr_num 0))
      (pr_if (u.left.eq o) (pr_if (b.left.eq o) (o.pair (u.right.pair b.right)) n) n)
    (pr_if (q.right.eq (pr_num 1))
      (pr_if (x.right.eq PR.zero) (pr_fetch l a.left i.succ x.left)
        (pr_if (g.left.eq o) (pr_fetch d a.left i.succ (x.left.pair (j.pair g.right))) n))
    (pr_if (q.right.eq (pr_num 2))
      (pr_if (b.left.eq o) (pr_fetch l a.left i.succ b.right) n)
      (pr_if (s.left.eq o) (pr_if (s.right.eq PR.zero) (o.pair x.right)
        (pr_fetch w i i (x.left.pair x.right.succ))) n))))

def entry : T := ⟨rawCell,pr_cell⟩
def row : T := ⟨fun r z => vec r entry z (r.S (r.left (r.right z))),
  (vector entry).pr.comp (PR.id.pair PR.id.right.left.succ)⟩
def levels : T := ⟨fun r z => vec r row z (r.left z),
  (vector row).pr.comp (PR.id.pair PR.id.left)⟩

def stage (t k : α) := R.pair t (R.pair k (vec R levels t k))
def value (t k f x : α) := fetch R (vec R row (stage R t k) t) t f x
def Done (t k f x y : α) := value R t k f x = ok R y

theorem pr_value {a b c d : Func} (h : PR a) (u : PR b) (v : PR c) (w : PR d) :
    PR (fun r i => value r (a r i) (b r i) (c r i) (d r i)) :=
  pr_fetch ((vector row).pr.comp ((h.pair (u.pair ((vector levels).pr.comp (h.pair u)))).pair h)) h v w

theorem value_fn {t k f x : α → α} (a : Geo.Fn R.M t) (b : Geo.Fn R.M k)
    (c : Geo.Fn R.M f) (d : Geo.Fn R.M x) :
    Geo.Fn R.M (fun i => value R (t i) (k i) (f i) (x i)) := by
  let u : T := ⟨fun r z => value r (r.left z) (r.left (r.right z)) (r.left (r.right (r.right z)))
    (r.right (r.right (r.right z))),
      pr_value PR.id.left PR.id.right.left PR.id.right.right.left PR.id.right.right.right⟩
  have e := sub_fn R u (a.pair (b.pair (c.pair d)))
  simp only [u,← R.p,R.left_pair,R.right_pair] at e
  exact e

theorem ad_done {t k f x y : α → α} (a : Geo.Fn R.M t) (b : Geo.Fn R.M k)
    (c : Geo.Fn R.M f) (d : Geo.Fn R.M x) (e : Geo.Fn R.M y) :
    Geo.Ad R.M (fun i => Done R (t i) (k i) (f i) (x i) (y i)) := by
  have u := (value_fn R a b c d).eq ((R.M.K R.one).pair e)
  rw [← R.p] at u; exact u

theorem done_bound {t k f x y : α} (a : Done R t k f x y) : x < f := by
  by_contra h
  unfold Done value fetch condV at a
  rw [if_neg h] at a; exact missing R y a

def now (t k i c : α) := fetch R (read R (vec R levels t k) k c) t (R.S i)
def old (t k i : α) := fetch R (vec R row (stage R t k) i) i i

theorem now_eq {k c : α} (h : c < k) (t i : α) : now R t k i c = value R t c (R.S i) := by
  unfold now value
  rw [slot _ _ _ _ _ h]
  simp only [levels,R.left_pair,stage]

theorem old_eq {t i : α} (h : R.S i ≤ t) (k : α) : old R t k i = value R t k i := by
  funext x
  unfold old value fetch condV
  by_cases l : x < i
  · rw [if_pos l,if_pos l]
    obtain ⟨j,rfl⟩ := (prev R i).resolve_left (fun e => (not_lt.mpr (base R _) (e ▸ l)))
    rw [pred_step,slot R _ _ _ _ (ltS R j),slot R _ _ _ _
      ((ltS R j).trans_le ((ltS R _).le.trans h))]
  rw [if_neg l,if_neg l]

theorem unfold_done {t i : α} (h : R.S i ≤ t) (k x y : α) :
    Done R t k (R.S i) x y ↔ x < R.S i ∧
      body R k x (now R t k i) (value R t k i) = ok R y := by
  by_cases l : x < R.S i
  · rw [← old_eq R h,Done,value,fetch,condV,if_pos l,pred_step,slot R _ _ _ _ ((succ_le R).mp h)]
    simp only [row,R.left_pair,R.right_pair,l,true_and]
    rw [slot R entry _ _ _ l]
    simp only [entry,rawCell,stage,cell,R.left_pair,R.right_pair]; rfl
  exact iff_of_false (fun a => l (done_bound R a)) (fun a => l a.1)

theorem empty (t k x y : α) : ¬Done R t k R.zero x y := fun a => not_lt.mpr (base R _) (done_bound R a)

end
end R5TranslateEval
