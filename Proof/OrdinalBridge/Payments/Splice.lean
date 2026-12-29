import OrdinalBridge.Payments.Reserve

/-! One vertical splice, with the unedited left columns and the aligned right
columns simultaneously present on the physical parent path. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair.Incoming
open OmegaY YNext.TreeBook
open OmegaY.PTO (old old_ge old_lt)
open Projection (Walk text work)
noncomputable section
variable {E P N K n m c x y u r d v : ℕ} {F G H : Frame} {s a : Row}
  {L M : List ℕ} {z w : ℕ → List ℕ}

def part (z : ℕ → List ℕ) (c n : ℕ) := (List.range' c n).flatMap z

theorem part_add (z : ℕ → List ℕ) (c m n : ℕ) :
    part z c (m+n) = part z c m ++ part z (c+m) n := by
  rw [part,←List.range'_append_1,List.flatMap_append]; rfl

theorem part_shift {i j : ℕ} (h : ∀ t, t<n → z (i+t)=w (j+t)) : part z i n = part w j n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [part,part,List.range'_1_concat,List.range'_1_concat,List.flatMap_append,List.flatMap_append,
      List.flatMap_singleton,List.flatMap_singleton,h n (Nat.lt_succ_self _)]
    exact congrArg (· ++ w (j+n)) (ih fun t l => h t (by omega))

theorem text_part (z : ℕ → List ℕ) (h : c≤n) :
    text z n = text z c ++ part z c (n-c) := by
  have e := part_add z 0 c (n-c)
  rw [Nat.zero_add,Nat.add_sub_of_le h] at e
  rw [text,text,List.range_eq_range',List.range_eq_range'];exact e

def splice (K E N c u : ℕ) (z w : ℕ → List ℕ) (x : ℕ) :=
  if x<c then w x else if x<u then (z x).map (paint K E N) else w (x-(u-c))

theorem splice_right (K E N : ℕ) (l : c<u) (z w : ℕ → List ℕ) (x : ℕ) :
    splice K E N c u z w (old c u x) = w x := by
  rcases lt_or_ge x c with h|h
  · rw [old_lt h,splice,if_pos h]
  rw [old_ge h,splice,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel]

theorem splice_word (K E N : ℕ) (l : c<u) (q : u<n) (z w : ℕ → List ℕ) :
    text (splice K E N c u z w) (n+(u-c)) =
      text w c ++ (part z c (u-c)).map (paint K E N) ++ part w c (n-c) := by
  let f := splice K E N c u z w
  have left : text f c = text w c := by
    rw [text,text,List.range_eq_range']
    exact part_shift (i:=0) (j:=0) (by intro t h; simp [f,splice,h])
  have mid : part f c (u-c) = (part z c (u-c)).map (paint K E N) := by
    have t : part f c (u-c) = part (fun i => (z i).map (paint K E N)) c (u-c) := by
      apply part_shift; intro i h
      rw [show f=splice K E N c u z w from rfl,splice,if_neg (by omega),if_pos (by omega)]
    rw [t,part,part,List.map_flatMap]
  have right : part f u (n-c) = part w c (n-c) := by
    apply part_shift; intro i _
    rw [show f=splice K E N c u z w from rfl,splice,if_neg (by omega),if_neg (by omega),
      show u+i-(u-c)=c+i by omega]
  rw [text_part _ (show c≤n+(u-c) by omega),left,show n+(u-c)-c=(u-c)+(n-c) by omega,
    part_add,mid,Nat.add_sub_of_le l.le,right,List.append_assoc]

theorem insert_many (h : ∀ i∈L, i<v) (M : List ℕ) : Edits (v::M) (L++v::M) L.length := by
  induction L with
  | nil => exact .nil
  | cons x L ih =>
    have t := h x (by simp)
    have f := ih (fun i e => h i (List.mem_cons_of_mem x e))
    rw [List.length_cons,Nat.add_comm,List.cons_append]
    cases v with
    | zero => omega
    | succ v => exact .join (.one (L:=[]) (Nat.le_of_lt_succ t)) (Projection.prepend f [x])

local notation "D₀" => paste F H c u a
local notation "A₀" => extra K E N

theorem paste_grid (p : Align F H K c u a a) (bd : (D₀).width ≤ N)
    (f : Grid F K A₀ z) (g : Grid H K A₀ w) : Grid D₀ K E (splice K E N c u z w) := by
  intro x l
  have b := l.trans_le bd
  have right (y : ℕ) (hy : y<H.width) (eq : x=old c u y) :
      Column D₀ K E x 1 (splice K E N c u z w x) := by
    subst x
    rw [splice_right K E N p.cu]
    exact (g y hy).retain b p.edit.carry.limit.symm (p.right_leaf y)
  have m := p.cu
  have n := p.uw
  rcases lt_or_ge x c with h|h
  · exact right x ((h.trans m).trans n |>.trans_eq p.edit.width.symm) (old_lt h).symm
  rcases lt_or_ge x u with t|t
  · rw [splice,if_neg h.not_gt,if_pos t]
    exact (f x (t.trans n)).duplicate b rfl (Align.left_leaf t)
  obtain ⟨y,k,rfl⟩ := p.tail_pos t
  apply right y _ rfl
  rw [p.edit.width]
  change old c u y < F.width+(u-c) at l
  rw [old_ge k] at l;omega

/-- No pre-existing physical pair is removed. Every aligned column is still
present at its old-map index, including the columns before c. -/
theorem paste_pay (p : Align F H K c u a a) (bd : (D₀).width ≤ N)
    (f : Grid F K A₀ z) (g : Grid H K A₀ w) :
    ∃ q, Grid D₀ K E q ∧ (∀ i, q (old c u i)=w i) ∧
      (∀ i, c ≤ i → i < u → q i=(z i).map (paint K E N)) ∧
      Edits (text w H.width) (text q (D₀).width) (part z c (u-c)).length := by
  have m := p.cu
  have n := p.uw
  have h : c<H.width := (m.trans n).trans_eq p.edit.width.symm
  refine ⟨_,paste_grid p bd f g,splice_right _ _ _ m z w,
    fun i l r => by rw [splice,if_neg l.not_gt,if_pos r],?_⟩
  obtain ⟨v,M,e,lo⟩ := (g c h).first p.edit.carry.target h
  have room (i) (b : i∈(part z c (u-c)).map (paint K E N)) : i<v := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
    exact (paint_lt _ _ _ _).trans_le lo
  have split : part w c (F.width-c) = v::(M++part w (c+1) (F.width-c-1)) := by
    rw [show F.width-c=F.width-c-1+1 by omega,part,List.range'_succ,List.flatMap_cons,e];rfl
  change Edits _ (text _ (F.width+(u-c))) _
  rw [p.edit.width,text_part w (m.trans n).le,splice_word _ _ _ m n,split,List.append_assoc]
  have t := insert_many room (M++part w (c+1) (F.width-c-1))
  rw [List.length_map] at t
  exact Projection.prepend t (text w c)

#print axioms paste_grid
#print axioms splice_word
#print axioms paste_pay
end
end WeakRelay.LinkFair.Incoming
