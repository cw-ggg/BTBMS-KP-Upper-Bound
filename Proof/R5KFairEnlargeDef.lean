import R5KFairEnlargeShape
set_option autoImplicit false
noncomputable section
namespace R5KFairEnlarge
open Function
open R5KFairOrdinal (Z digit digit_index small num upper large num_mem small_mem upper_mem large_mem raw)
variable {n m : ℕ} {f g : Fam}

theorem F.over (h : F n f) (P : Env → Z → Prop)
    (a : ∀ r, Ren r → ∀ i u, F i u → i ≤ n-1 → Def (fun s => P (r s) (u s))) :
    Def (fun s => ∃ z ∈ f s, P s z) := by
  induction h generalizing P with
  | base b t =>
    obtain ⟨v,e⟩ := Ren.tail.term b t
    have d := (Def.lt b (.var 0) v).and (a _ Ren.tail _ _ (.base b (.var 0)) le_rfl)
    rw [← e] at d
    have k : Def (fun s => ∃ i < get b t s, P s (digit b i)) := by
      apply d.ex.iff; intro s
      exact ⟨fun ⟨x,j,y⟩ => ⟨x b,j,y⟩,fun ⟨i,j,y⟩ => ⟨fun _ => i,j,y⟩⟩
    cases b
    · apply k.iff; intro s; simp only [comp_apply,show digit false = num from rfl,num_mem]
      constructor
      · rintro ⟨i,j,y⟩; exact ⟨_,⟨i,j,rfl⟩,y⟩
      rintro ⟨_,⟨i,j,rfl⟩,y⟩; exact ⟨_,j,y⟩
    have low := a _ Ren.tail _ _ (.base false (.var 0)) le_rfl
    apply (low.ex.or k).iff; intro s
    constructor
    · rintro (⟨x,h⟩|⟨i,l,h⟩)
      · exact ⟨num (x false),(upper_mem _ _).mpr (.inl ((small_mem _).mpr ⟨_,rfl⟩)),h⟩
      exact ⟨upper i,(upper_mem _ _).mpr (.inr ⟨_,l,rfl⟩),h⟩
    rintro ⟨z,m,h⟩; rcases (upper_mem _ _).mp m with j|⟨i,l,rfl⟩
    · obtain ⟨i,rfl⟩ := (small_mem _).mp j; exact .inl ⟨fun _ => i,h⟩
    exact .inr ⟨i,l,h⟩
  | one h _ => apply (a _ Ren.id _ _ h le_rfl).iff; simp
  | join _ _ ih jh =>
    apply ((ih P (fun r e i u k l => a r e i u k (by omega))).or
      (jh P (fun r e i u k l => a r e i u k (by omega)))).iff
    intro s; simp only [ZFSet.mem_union]; grind
  | guard d _ ih =>
    apply ((ih P (fun r e i u k l => a r e i u k (by omega))).and d).iff
    intro s; simp only [condSet,ZFSet.mem_sep]; grind
  | bind _ ih =>
    apply (ih (fun s => P (tail s)) (fun _ e _ _ k _ => a _ (Ren.tail.comp e) _ _ k (by omega))).ex.iff
    intro s; simp only [mem_pack,show ∀ x, tail (push x s) = s from fun _ => rfl]; grind

theorem F.same (h : F n f) (j : F m g) : Def (fun s => f s = g s) := by
  induction hk : n+m using Nat.strong_induction_on generalizing f g n m with
  | h k ih =>
    by_cases e : k = 0
    · obtain rfl : n = 0 := by omega
      obtain rfl : m = 0 := by omega
      cases h with | base b t =>
       cases j with | base c v =>
        by_cases eq : b = c
        · subst c
          apply ((Def.lt b t v).or (Def.lt b v t)).neg.iff
          intro s; simp only [comp_apply]; exact ⟨fun z => congrArg _ (by omega),fun z => by
            have := (digit_index z).2; omega⟩
        apply Def.bot.iff; exact fun _ => iff_of_false id (fun z => eq (digit_index z).1)
    have sub {u v : Fam} {i l : ℕ} (d : F i u) (a : F l v) (w : i+l = k) :
        Def (fun s => ∀ x ∈ u s, x ∈ v s) := by
      apply (d.over (fun s x => x ∉ v s) ?_).neg.iff (by simp)
      intro r b p y j t
      apply Def.neg
      apply ((a.ren b).over (fun s z => y s = z) ?_).iff (by simp)
      intro r' c q z l' t'
      exact ih (p+q) (by omega) (j.ren c) l' rfl
    apply ((sub h j hk).and (sub j h (by omega))).iff
    exact fun s => ⟨fun a => ZFSet.ext (fun x => ⟨a.1 x,a.2 x⟩),by intro a; rw [a]; simp⟩

theorem ObjF.same (h : ObjF f) (j : ObjF g) : Def (fun s => f s = g s) := by
  obtain ⟨_,a⟩ := h; obtain ⟨_,b⟩ := j; exact a.same b

theorem ObjF.mem (h : ObjF f) (j : ObjF g) : Def (fun s => f s ∈ g s) := by
  obtain ⟨_,a⟩ := j
  apply (a.over (fun s z => f s = z) ?_).iff (by simp)
  exact fun _ e _ _ b _ => (h.ren e).same ⟨_,b⟩

end R5KFairEnlarge
