import R5TranslateLeavesGraph

/-! 不对非标准程序或非标准概括矩阵进行外部解码。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateLeaves
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperTranslation R5UpperKB.Machine
open GapStudy.ThreeSort.Arithmetic
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)

def X (u : α) := R.left (R.right u)
def Y (u : α) := R.left (R.right (R.right u))
def Body (u : α) := R.left (R.right (R.right (R.right u)))

def OpenRaw (u : α) := ∃ k, Large R k ∧ X R u = R.S k ∧
  R.left u = PAWord.liftP.val R (inst R k)

def OpenComp (u : α) :=
  (Large R (X R u) ∨ Large R (Y R u) ∨ Large R (Body R u)) ∧
  Run R PAWord.arithmetic (Body R u) ∧ ¬Free R true (Y R u) (Body R u) ∧
  R.left u = PAWord.liftP.val R ((PAWord.comp T.id.r.l T.id.r.r.l T.id.r.r.r.l).get R u)

def Origin (u : α) (p : Formula) := R.left u = lifted R p ∧
  ((∃ x, X R u = num R x ∧ p = paAt x) ∨ p = inductionOn lessIndex ∨
    ∃ x y b, X R u = num R x ∧ Y R u = num R y ∧ Body R u = num R (formulaCode b) ∧
      b.arith ∧ ¬b.free true y ∧ p = comprehension x y b)

theorem base {u p} (h : Origin R u p) : Second.Base paBase p := by
  rcases h.2 with ⟨x,_,rfl⟩|rfl|⟨_,_,_,_,_,_,a,b,rfl⟩
  · exact .number (paAt_range ▸ Set.mem_range_self x)
  · exact .induction
  exact .comp a b

theorem either_num (x : α) : Large R x ∨ ∃ i, x = num R i := by
  by_cases e : Large R x
  · exact .inl e
  obtain ⟨i,h⟩ := not_forall.mp e
  exact .inr (below R (i+1) (by rw [num,R.s]; exact R.M.lt_next_iff.mpr (le_of_not_gt h)))

variable (hp : PairLaw R)
include hp

theorem term_num (a : T) (i : ℕ) : a.get R (num R i) = num R (a.get RawModel.standardModel i) := by
  obtain ⟨c,h,v⟩ := a.pr
  exact R.functional _ _ _ _ (v R _) (finite_run R hp h (v _ _))

theorem inst_num (k : ℕ) : PAWord.liftP.val R (inst R (num R k)) = lifted R (paAt (k+1)) := by
  rw [inst,term_num R hp,PAWord.sentence_std,lift_num R hp]; rfl

theorem comp_num (u : α) {x y : ℕ} {b : Formula} (a : X R u = num R x)
    (e : Y R u = num R y) (v : Body R u = num R (formulaCode b)) :
    PAWord.liftP.val R ((PAWord.comp T.id.r.l T.id.r.r.l T.id.r.r.r.l).get R u) =
      lifted R (comprehension x y b) := by
  unfold X at a; unfold Y at e; unfold Body at v
  apply Eq.trans _ (lift_num R hp _)
  apply congrArg
  simp only [PAWord.comp,PAWord.neg,PAWord.ex,PAWord.arr,PAWord.con,T.id,T.l,T.r,T.pair,T.lit,
    a,e,v,num_pair R hp]
  rfl

theorem resolve {u : α} (k : IsCode R (Body R u)) (h : Branch R u) :
    (∃ p, Origin R u p) ∨ OpenRaw R u ∨ OpenComp R u := by
  rcases h with ⟨e,g⟩|⟨i,e,g⟩|g|⟨m,n,g⟩
  · exact .inl ⟨paAt 0,by rw [paAt]; exact g,.inl ⟨0,e,rfl⟩⟩
  · rcases either_num R i with t|⟨j,rfl⟩
    · exact .inr (.inl ⟨i,t,e,g⟩)
    exact .inl ⟨paAt (j+1),g.trans (inst_num R hp j),.inl ⟨j+1,e,rfl⟩⟩
  · exact .inl ⟨_,g.trans (ind_code R u),.inr (.inl rfl)⟩
  have gap (e : Large R (X R u) ∨ Large R (Y R u) ∨ Large R (Body R u)) : OpenComp R u :=
    ⟨e,m,n,g⟩
  rcases either_num R (X R u) with z|⟨x,hx⟩
  · exact .inr (.inr (gap (.inl z)))
  rcases either_num R (Y R u) with z|⟨y,hy⟩
  · exact .inr (.inr (gap (.inr (.inl z))))
  rcases either_num R (Body R u) with z|⟨i,hi⟩
  · exact .inr (.inr (gap (.inr (.inr z))))
  let b := R5UpperChecker.read i
  change Run R PAWord.arithmetic (Body R u) at m
  change ¬Free R true (Y R u) (Body R u) at n
  rw [hi,IsCode,run_num R hp] at k
  rw [hi,run_num R hp] at m
  rw [Free,hy,hi,num_pair R hp,run_num R hp] at n
  simp only [R5UpperChecker.tag,R5UpperChecker.val,Nat.unpair_pair] at n
  have v : Body R u = num R (formulaCode b) := hi.trans (congrArg (num R) k.symm)
  exact .inl ⟨_,g.trans (comp_num R hp u hx hy v),.inr (.inr ⟨x,y,b,hx,hy,v,m,n,rfl⟩)⟩
end
end R5TranslateLeaves
