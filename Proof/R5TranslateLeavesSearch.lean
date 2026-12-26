import R5TranslateLeavesGraph

/-! 在实际图上作内部区间归纳，不能外部迭代非标准次。 -/
set_option autoImplicit false
namespace R5TranslateLeaves
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB.Machine
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)

theorem segment {p : α → Prop} (d : Geo.Ad R.M p) {i y : α} (start : p i)
    (step : ∀ j, i ≤ j → j < y → p j → p (R.S j)) : ∀ j, i ≤ j → j ≤ y → p j := by
  let m := R.M
  have a := ((m.K i).le m.idFn).imp ((m.idFn.le (m.K y)).imp d)
  apply m.ind a
  · intro u _
    rwa [← le_antisymm u (m.zero i)]
  intro j h l r
  rcases lt_or_eq_of_le l with e|e
  · have k := m.lt_next_iff.mp e
    have t := (m.next _ _).mp r
    rw [← R.s]
    exact step _ k t (h k t.le)
  rwa [← e]

theorem graph_ad (c x y : α) : Geo.Ad R.M (fun j => Graph R c (R.pair x j) y) := by
  unfold Graph Yes
  rw [R.p]
  let m := R.M
  apply m.ex (p:=fun j t => W (indexOf D.fuel.code)
    (m.pair (name R c) (m.pair (m.pair x j) y)) t)
  exact fun a b => R.relation _ ((m.K _).pair (((m.K _).pair a).pair (m.K _))) b

def SearchStep (c x j y : α) :=
  Graph R (S R c) (R.pair x j) y ↔
    (y = j ∧ Graph R c (R.pair x j) R.zero) ∨ (j < y ∧ Graph R (S R c) (R.pair x (R.S j)) y ∧
      ∃ v, Graph R c (R.pair x j) v ∧ v ≠ R.zero)

theorem search_clause (c x i y : α)
    (atStart : SearchStep R c x i y)
    (law : ∀ j, i ≤ j → j ≤ y → SearchStep R c x j y) :
    Graph R (S R c) (R.pair x i) y ↔ ¬ y < i ∧ Graph R c (R.pair x y) R.zero ∧
      ∀ j, ¬ j < i → j < y → ∃ v, Graph R c (R.pair x j) v ∧ v ≠ R.zero := by
  have d := graph_ad R (S R c) x y
  constructor
  · intro h
    have l : i ≤ y := (atStart.mp h).elim (fun e => e.1.symm.le) (fun e => e.1.le)
    have along := segment R d (y:=y) h (fun j m n u =>
      (((law j m n.le).mp u).resolve_left (fun e => n.ne' e.1)).2.1)
    have endAt := ((law y l le_rfl).mp (along y l le_rfl)).resolve_right
      (fun e => lt_irrefl y e.1)
    refine ⟨not_lt.mpr l,endAt.2,fun j m n => ?_⟩
    have k := le_of_not_gt m
    exact (((law j k n.le).mp (along j k n.le)).resolve_left (fun e => n.ne' e.1)).2.2
  rintro ⟨l,last,before⟩
  by_contra missing
  have a := le_of_not_gt l
  have no := segment R d.neg (y:=y) missing (fun j m n u v =>
    u ((law j m n.le).mpr (.inr ⟨n,v,before j (not_lt.mpr m) n⟩)))
  exact no y a le_rfl ((law y a le_rfl).mpr (.inl ⟨rfl,last⟩))

theorem search_full (eq : Equations R) (c x i y : α) :
    Graph R (S R c) (R.pair x i) y ↔ ¬ y < i ∧ Graph R c (R.pair x y) R.zero ∧
      ∀ j, ¬ j < i → j < y → ∃ v, Graph R c (R.pair x j) v ∧ v ≠ R.zero :=
  search_clause R c x i y (eq.2.2.2.2.2.2.2 _ _ _ _) (fun _ _ _ => eq.2.2.2.2.2.2.2 _ _ _ _)
end
end R5TranslateLeaves
