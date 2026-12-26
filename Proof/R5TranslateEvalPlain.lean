import R5TranslateEvalText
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
open R5TranslateVerified (T.eval Program Binary PlainStep)

def Total (k : α) := ∀ x, ∃ y, run R k x y

theorem totalJ {a b : α} (p : Total R a) (q : Total R b) : Total R (J R a b) := by
  intro x
  obtain ⟨u,h⟩ := p x
  obtain ⟨v,m⟩ := q x
  exact ⟨_,(runJ R _ _ _ _).mpr ⟨_,_,h,m,rfl⟩⟩

theorem totalC {a b : α} (p : Total R a) (q : Total R b) : Total R (C R a b) := by
  intro x
  obtain ⟨u,h⟩ := q x
  obtain ⟨v,m⟩ := p u
  exact ⟨_,(runC R _ _ _ _).mpr ⟨_,h,m⟩⟩

theorem totalI {a b : α} (p : Total R a) (q : Total R b) : Total R (I R a b) := by
  intro z
  obtain ⟨x,i,rfl⟩ : ∃ x i, R.pair x i = z := ⟨_,_,R.pair_unpair _⟩
  have d : Geo.Ad R.M (fun j => ∃ y, run R (I R a b) (R.pair x j) y) := by
    apply R.M.ex
    intro j y h g
    exact ad_run R (R.M.K _) (pair_fn R (R.M.K _) h) g
  refine R.M.ind d ?_ ?_ i
  · obtain ⟨_,v⟩ := p x
    rw [← R.z]; exact ⟨_,(runI0 R _ _ _ _).mpr v⟩
  rintro j ⟨v,h⟩
  obtain ⟨_,m⟩ := q (R.pair x (R.pair j v))
  rw [← R.s]; exact ⟨_,(runIS R _ _ _ _ _).mpr ⟨_,h,m⟩⟩

theorem total_small {k : α} (l : k < num R 4) : Total R k := by
  obtain ⟨n,rfl⟩ := R5TranslateLeaves.below R _ l
  have a := (R5TranslateLeaves.num_lt R _ _).mp l
  intro x
  have e : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases e with rfl|rfl|rfl|rfl
  · exact ⟨_,(run0 R _ _).mpr rfl⟩
  · exact ⟨_,(run1 R _ _).mpr rfl⟩
  · exact ⟨_,(run2 R _ _).mpr rfl⟩
  exact ⟨_,(run3 R _ _).mpr rfl⟩

section
open R5TranslateVerified

theorem toJ (a b : R5TranslateVerified.T) (z : α) :
    (a.join b).eval R z = J R (a.eval R z) (b.eval R z) := by
  simp only [T.join,T.plus4,T.eval,J,block_step,four]; rfl

theorem toI (a b : R5TranslateVerified.T) (z : α) :
    (a.recu b).eval R z = I R (a.eval R z) (b.eval R z) := by
  simp only [T.recu,T.plus4,T.eval,I,J,block_step,four]; rfl

theorem toC (a b : R5TranslateVerified.T) (z : α) :
    (a.compose b).eval R z = C R (a.eval R z) (b.eval R z) := by
  simp only [T.compose,T.plus4,T.eval,C,I,J,block_step,four,twice_succ]; rfl

theorem toS (a : R5TranslateVerified.T) (z : α) :
    a.search.eval R z = S R (a.eval R z) := by
  simp only [T.search,T.plus4,T.eval,S,block_step,four,twice_succ]; rfl

theorem toName (z : α) : (T.graph T.arg).eval R z = name R z := by
  rw [T.graph,toC,toJ,toC]; rfl
end

theorem ad_total : Geo.Ad R.M (fun k => Total R (plainProg.val R k)) := by
  unfold Total
  apply R.M.all
  intro k x a b
  apply R.M.ex
  intro j y d e
  exact ad_run R (sub_fn R (T.use plainProg T.id) (a.comp d)) (b.comp d) e

theorem total {c : α} (p : Plain R c) : Total R (plainProg.val R c) := by
  have d := (R.M.idFn.lt (R.M.K (R.S c))).imp (ad_total R)
  refine ti R d ?_ c (ltS R c)
  intro k ih h
  rcases p k h with ⟨l,e⟩|⟨u,_,⟨l,r,j⟩|e⟩
  · rw [e]; exact total_small R l
  · have a := ih _ l (l.trans h)
    have b := ih _ r (r.trans h)
    rcases j with j|j|j
    · rw [j.2,toJ]; exact totalJ R a b
    · rw [j.2,toC]; exact totalC R a b
    rw [j.2,toI]; exact totalI R a b
  rw [e.2]; exact fun _ => ⟨_,(run0 R _ _).mpr rfl⟩
end
end R5TranslateEval
