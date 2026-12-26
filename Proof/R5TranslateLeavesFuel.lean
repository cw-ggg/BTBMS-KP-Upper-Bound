import R5TranslateLeavesPA

/-! 对同一 `D.fuel`，用给定的返回一见证触发局部构造子方程。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5TranslateLeaves
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperTranslation R5UpperKB.Machine
open Raw (Func Pred PR PRPred)
open Nat.Partrec (Code)
noncomputable section
local notation "M" => RawModel.standardModel

variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)

/-- 只用在数词上沿正向转移的谓词。存在量词不要求见证为标准数。 -/
structure Q where
  holds : Pred
  ad : ∀ {N : Type} [LinearOrder N] [Zero N] {V : ℕ → N → N → Prop}
    (r : RawModel V), Geo.Ad r.M (holds r)
  push : ∀ {N : Type} [LinearOrder N] [Zero N] {V : ℕ → N → N → Prop}
    (r : RawModel V), PairLaw r → ∀ n, holds M n → holds r (num r n)

namespace Q

def atom (a : B) : Q := ⟨a.holds,fun r => Raw.admissible r a.pr,
  fun r p n => (pred_num r p a.pr n).mpr⟩

def and (a b : Q) : Q := ⟨fun r z => a.holds r z ∧ b.holds r z,
  fun r => (a.ad r).and (b.ad r),fun r p n h => ⟨a.push r p n h.1,b.push r p n h.2⟩⟩

def imp (a : B) (b : Q) : Q := ⟨fun r z => a.holds r z → b.holds r z,
  fun r => (Raw.admissible r a.pr).imp (b.ad r),
  fun r p n h k => b.push r p n (h ((pred_num r p a.pr n).mp k))⟩

def ex (a : Q) : Q where
  holds r z := ∃ y, a.holds r (r.pair z y)
  ad r := by
    rw [r.p]
    exact r.M.ex (p:=fun x y => a.holds r (r.M.pair x y))
      (fun x y => (a.ad r).subst (x.pair y))
  push r p n h := by
    obtain ⟨y,k⟩ := h
    exact ⟨num r y,by rw [num_pair r p]; exact a.push r p _ k⟩
end Q

def T.up (a : T) : T := ⟨fun r z => a.get r (r.left z),a.pr.comp T.id.l.pr⟩
def yes (c x y t : T) : B :=
  ⟨fun r z => Yes r D (c.get r z) (x.get r z) (y.get r z) (t.get r z),
    (c.pr.pair (x.pr.pair y.pr)).rel t.pr D.fuel.ns⟩
def hit (c x y t : T) := yes (idx c) x y t

def yesSome (c x y : T) : Q := Q.ex (Q.atom (yes c.up x.up y.up T.id.r))
def out (c x y : T) := yesSome (idx c) x y

theorem hit_def (c x y t : T) (z : α) : (hit c x y t).holds R z ↔
    Yes R D ((idx c).get R z) (x.get R z) (y.get R z) (t.get R z) := Iff.rfl

theorem yesSome_def (c x y : T) (z : α) : (yesSome c x y).holds R z ↔
    ∃ t, Yes R D (c.get R z) (x.get R z) (y.get R z) t := by
  simp only [yesSome,Q.ex,Q.atom,yes,T.up,T.r,T.id,R.left_pair,R.right_pair]

theorem out_def (c x y : T) (z : α) : (out c x y).holds R z ↔
    ∃ t, Yes R D ((idx c).get R z) (x.get R z) (y.get R z) t := yesSome_def _ _ _ _ _

theorem yes_std' (e x y : ℕ) : (∃ t, Yes M D e x y t) ↔ standard e x y := by
  simp only [yes_std]; rfl

theorem out_std (c x y : T) (z : ℕ) : (out c x y).holds M z ↔
    (M).run (text (c.get M z)) (x.get M z) (y.get M z) := by
  rw [out_def,idx_std,yes_std',(M).graph]

theorem hit_std {c x y t : T} {z : ℕ} (h : (hit c x y t).holds M z) :
    (M).run (text (c.get M z)) (x.get M z) (y.get M z) :=
  (out_std _ _ _ _).mp ((out_def _ _ _ _ _).mpr ⟨t.get M z,h⟩)

def unary (c x y u t s : T) :=
  (Q.imp ((hit c x y t).and (hit c x u s)) (Q.atom (y.eq u))).and
  ((Q.ex (out (plain c).up x.up T.id.r)).and
  ((Q.imp (yes c x y t) (out c (x.pair y) (T.lit 1))).and
   (Q.imp (hit c (x.pair y) (T.lit 1) t) (yesSome c x y))))

theorem unary_std (c x y u t s : T) (z : ℕ) : (unary c x y u t s).holds M z := by
  refine ⟨fun h => (M).functional _ _ _ _ (hit_std h.1) (hit_std h.2),?_,?_,?_⟩
  · obtain ⟨v,h⟩ := (M).total _ (RawSyntax.noSearch (text (c.get M z))) (x.get M z)
    refine ⟨v,(out_std _ _ _ _).mpr ?_⟩
    simp only [T.up,T.id,T.r,(M).left_pair,(M).right_pair,plain_std,text_index]
    exact h
  · intro h
    rw [out_std,PAWord.lit_get]
    apply ((M).test _ _ _).mp
    rw [index_text]
    exact (yes_std' _ _ _).mp ⟨t.get M z,h⟩
  intro h
  rw [yesSome_def,yes_std',← index_text (c.get M z),(M).test]
  have r := hit_std h
  rw [PAWord.lit_get] at r
  exact r

def paired (c d x y t s : T) :=
  (Q.imp (hit (pairC c d) x y t) ((out c x y.l).and (out d x y.r))).and
    (Q.imp ((hit c x y.l t).and (hit d x y.r s)) (out (pairC c d) x y))

theorem paired_std (c d x y t s : T) (z : ℕ) : (paired c d x y t s).holds M z := by
  constructor
  · intro h
    have r := hit_std h
    rw [pair_std,text_index,(M).pair_eq] at r
    obtain ⟨a,b,v,w,e⟩ := r
    refine ⟨(out_std _ _ _ _).mpr ?_,(out_std _ _ _ _).mpr ?_⟩
    · simp only [T.l,e,(M).left_pair]; exact v
    simp only [T.r,e,(M).right_pair]; exact w
  intro h
  rw [out_std,pair_std,text_index,(M).pair_eq]
  exact ⟨_,_,hit_std h.1,hit_std h.2,((M).pair_unpair _).symm⟩

def compose (c d x y u t s : T) :=
  (Q.imp (hit (compC c d) x y t) (Q.ex
    ((out d.up x.up T.id.r).and (out c.up T.id.r y.up)))).and
  (Q.imp ((hit d x u t).and (hit c u y s)) (out (compC c d) x y))

theorem compose_std (c d x y u t s : T) (z : ℕ) : (compose c d x y u t s).holds M z := by
  constructor
  · intro h
    have r := hit_std h
    rw [comp_std,text_index,(M).comp_eq] at r
    obtain ⟨a,v,w⟩ := r
    refine ⟨a,(out_std _ _ _ _).mpr ?_,(out_std _ _ _ _).mpr ?_⟩
    · simp only [T.up,T.id,T.r,(M).left_pair,(M).right_pair]; exact v
    simp only [T.up,T.id,T.r,(M).left_pair,(M).right_pair]; exact w
  intro h
  rw [out_std,comp_std,text_index,(M).comp_eq]
  exact ⟨_,hit_std h.1,hit_std h.2⟩

def recurse (c d x i y u t s : T) :=
  let h := precC c d
  let base := x.pair (T.lit 0)
  let next := x.pair i.s
  let prev := x.pair i
  let step (v : T) := x.pair (i.pair v)
  (Q.imp (hit h base y t) (out c x y)).and
  ((Q.imp (hit c x y t) (out h base y)).and
  ((Q.imp (hit h next y t) (Q.ex ((out h.up prev.up T.id.r).and
    (out d.up (x.up.pair (i.up.pair T.id.r)) y.up)))).and
  (Q.imp ((hit h prev u t).and (hit d (step u) y s)) (out h next y))))

theorem recurse_std (c d x i y u t s : T) (z : ℕ) : (recurse c d x i y u t s).holds M z := by
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    have r := hit_std h
    rw [prec_std,text_index,PAWord.pair_get,PAWord.lit_get] at r
    exact (out_std _ _ _ _).mpr (((M).prec_zero _ _ _ _).mp r)
  · intro h
    rw [out_std,prec_std,text_index,PAWord.pair_get,PAWord.lit_get]
    exact ((M).prec_zero _ _ _ _).mpr (hit_std h)
  · intro h
    have r := hit_std h
    rw [prec_std,text_index,T.pair,T.s,(M).prec_succ] at r
    obtain ⟨a,v,w⟩ := r
    refine ⟨a,(out_std _ _ _ _).mpr ?_,(out_std _ _ _ _).mpr ?_⟩
    · simp only [T.up,T.id,T.r,(M).left_pair,(M).right_pair,prec_std,text_index]; exact v
    simp only [T.pair,T.up,T.id,T.r,(M).left_pair,(M).right_pair]; exact w
  intro h
  have r := hit_std h.1
  rw [prec_std,text_index] at r
  rw [out_std,prec_std,text_index,T.pair,T.s,(M).prec_succ]
  exact ⟨_,r,hit_std h.2⟩

/-- 只递推一次搜索，保留起点和有定义且非零的返回值。 -/
def search (c x i y u t s : T) :=
  let start := x.pair i
  let next := x.pair i.s
  let r := searchC c
  let zero := T.lit 0
  (Q.imp (hit r start i t) (out c start zero)).and
  ((Q.imp (hit c start zero t) (out r start i)).and
  ((Q.imp (hit r start y t) (Q.atom (y.lt i).neg)).and
  ((Q.imp ((hit r start y t).and (i.lt y))
    ((out r next y).and (Q.ex ((out c.up start.up T.id.r).and
      (Q.atom (T.id.r.eq zero).neg))))).and
  (Q.imp ((hit r next y t).and ((hit c start u s).and (u.eq zero).neg)) (out r start y)))))

theorem search_std' (c x i y u t s : T) (z : ℕ) : (search c x i y u t s).holds M z := by
  have read (a b : T) : (out (searchC c) (x.pair a) b).holds M z ↔
      ¬ b.get M z < a.get M z ∧ (M).run (text (c.get M z))
        ((M).pair (x.get M z) (b.get M z)) 0 ∧ ∀ j, ¬ j < a.get M z → j < b.get M z →
        ∃ v, (M).run (text (c.get M z)) ((M).pair (x.get M z) j) v ∧ v ≠ 0 := by
    rw [out_std,search_std,text_index,T.pair,(M).rfind_eq,(M).less]; rfl
  have get {a b k : T} (h : (hit (searchC c) (x.pair a) b k).holds M z) :=
    (read a b).mp ((out_std _ _ _ _).mpr (hit_std h))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h
    rw [out_std,PAWord.lit_get]; exact (get h).2.1
  · intro h
    apply (read i i).mpr
    have a := hit_std h
    rw [PAWord.lit_get] at a
    exact ⟨lt_irrefl _,a,fun _ l e => (l e).elim⟩
  · exact fun h => (get h).1
  · intro h
    obtain ⟨_,r,j⟩ := get h.1
    have lt : i.get M z < y.get M z := h.2
    obtain ⟨v,m,n⟩ := j _ (lt_irrefl _) lt
    refine ⟨(read _ _).mpr ⟨not_lt.mpr (Nat.succ_le_of_lt lt),r,fun a p => j a
      (not_lt.mpr (Nat.le_of_succ_le (le_of_not_gt p)))⟩,v,(out_std _ _ _ _).mpr ?_,?_⟩
    · simp only [T.up,T.id,T.r,(M).left_pair,(M).right_pair]; exact m
    simp only [Q.atom,B.neg,T.eq,T.id,T.r,(M).right_pair,PAWord.lit_get]; exact n
  intro h
  obtain ⟨lt,r,j⟩ := get h.1
  refine (read _ _).mpr ⟨not_lt.mpr (Nat.le_of_succ_le (le_of_not_gt lt)),r,fun a p q => ?_⟩
  rcases lt_or_eq_of_le (le_of_not_gt p) with m|rfl
  · exact j _ (not_lt.mpr (Nat.succ_le_of_lt m)) q
  have k := h.2.2
  simp only [B.neg,T.eq,PAWord.lit_get] at k
  exact ⟨_,hit_std h.2.1,k⟩

def laws (c d x i y u t s : T) :=
  (unary c x y u t s).and ((paired c d x y t s).and ((compose c d x y u t s).and
    ((recurse c d x i y u t s).and (search c x i y u t s))))

theorem laws_std (c d x i y u t s : T) (z : ℕ) : (laws c d x i y u t s).holds M z :=
  ⟨unary_std _ _ _ _ _ _ _,paired_std _ _ _ _ _ _ _,compose_std _ _ _ _ _ _ _ _,
    recurse_std _ _ _ _ _ _ _ _ _,search_std' _ _ _ _ _ _ _ _⟩
end
end R5TranslateLeaves
