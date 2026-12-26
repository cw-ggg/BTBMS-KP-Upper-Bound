import R5UpperTranslationLayer

/-! 每个内部行号有三个位置。消去的两个辅助位置分别作全称化和分配叶。
    原行在第三个位置。位置的第二坐标是固定有限的，第一坐标取整个模型数域。 -/
set_option autoImplicit false
namespace R5UpperTranslation
open OneY.PairPTO.ACA
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)

def General (q p : α) := ∃ x, p = gen R 5 x q ∨ p = gen R 6 x q

def Dist (p : α) := ∃ x b c,
    (¬Free R false x c ∧ p = imp R (gen R 5 x (imp R b c)) (imp R (ex R 5 x b) c)) ∨
    (¬Free R true x c ∧ p = imp R (gen R 6 x (imp R b c)) (imp R (ex R 6 x b) c))

def Base (h i : α) (a : ℕ) (p : α) :=
  (a = 2 ∧ p = stmt R h i ∧ Leaf R (slot R h i)) ∨ (a = 1 ∧ Dist R p)

def Elim (h i q g : α) :=
  let u := R.right (slot R h i)
  let x := R.left u
  let b := R.left (R.right (R.right u))
  let c := R.right (R.right (R.right u))
  Prior R h i q ∧ q = imp R b c ∧
   ((¬Free R false x c ∧ g = gen R 5 x q ∧ stmt R h i = imp R (ex R 5 x b) c) ∨
    (¬Free R true x c ∧ g = gen R 6 x q ∧ stmt R h i = imp R (ex R 6 x b) c))

/-- 阶段 0 和 1 只在满足相应消去证据时开放。 -/
def Occurs (h i : α) (a : ℕ) (p : α) := i < R.S (top R h) ∧
  ((a = 2 ∧ p = stmt R h i) ∨ ∃ q g, Elim R h i q g ∧
    ((a = 0 ∧ p = g) ∨ (a = 1 ∧ p = imp R g (stmt R h i))))

def Earlier (h i : α) (a : ℕ) (p : α) := ∃ j b, (j < i ∨ j = i ∧ b < a) ∧ Occurs R h j b p

def Flat (h i : α) (a : ℕ) (p : α) := Base R h i a p ∨
  (∃ q, Earlier R h i a q ∧ Earlier R h i a (imp R q p)) ∨
  (∃ q, Earlier R h i a q ∧ General R q p)

variable {h i q g p : α} {a : ℕ}

theorem earlier (m : i < R.S (top R h)) (e : Prior R h i q) : Earlier R h i a q := by
  obtain ⟨j,l,r⟩ := e
  exact ⟨j,2,.inl l,l.trans m,.inl ⟨rfl,r.symm⟩⟩

theorem split_elim (m : i < R.S (top R h)) (e : Elim R h i q g) :
    Flat R h i 2 (stmt R h i) := by
  exact .inr (.inl ⟨g,⟨i,0,.inr ⟨rfl,by decide⟩,m,.inr ⟨q,g,e,.inl ⟨rfl,rfl⟩⟩⟩,
    ⟨i,1,.inr ⟨rfl,by decide⟩,m,.inr ⟨q,g,e,.inr ⟨rfl,rfl⟩⟩⟩⟩)

theorem original (ok : Check R h) (m : i < R.S (top R h)) : Flat R h i 2 (stmt R h i) := by
  have step := (ok.step R m).2.2.2
  rcases step with l|⟨k,s⟩|⟨k,u⟩|⟨k,⟨b,u⟩|⟨b,u⟩⟩
  · exact .inl (.inl ⟨rfl,rfl,l⟩)
  · exact .inr (.inl ⟨_,earlier R m k,earlier R m s⟩)
  · exact .inr (.inr ⟨_,earlier R m k,_,u⟩)
  · let x := R.left (R.right (slot R h i))
    exact split_elim R m (q:=_) (g:=gen R 5 x _) ⟨k,rfl,.inl ⟨b,rfl,u⟩⟩
  let x := R.left (R.right (slot R h i))
  exact split_elim R m (q:=_) (g:=gen R 6 x _) ⟨k,rfl,.inr ⟨b,rfl,u⟩⟩

theorem flatten (ok : Check R h) (atLine : Occurs R h i a p) : Flat R h i a p := by
  rcases atLine with ⟨m,⟨rfl,rfl⟩|⟨q,g,e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩⟩
  · exact original R ok m
  · refine .inr (.inr ⟨q,earlier R m e.1,R.left (R.right (slot R h i)),?_⟩)
    exact e.2.2.imp (fun t => t.2.1) (fun t => t.2.1)
  let u := R.right (slot R h i)
  refine .inl (.inr ⟨rfl,R.left u,R.left (R.right (R.right u)),R.right (R.right (R.right u)),?_⟩)
  rcases e with ⟨_,rfl,⟨v,rfl,s⟩|⟨v,rfl,s⟩⟩
  · exact .inl ⟨v,by rw [s]⟩
  exact .inr ⟨v,by rw [s]⟩

theorem final_occurs (ok : Check R h) :
    Occurs R h (top R h) 2 (lastProg.val R (R.right h)) :=
  ⟨by rw [R.s]; exact R.M.lt_next _,.inl ⟨rfl,(ok.last R).symm⟩⟩

end
end R5UpperTranslation
