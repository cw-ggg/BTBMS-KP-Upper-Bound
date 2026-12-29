import R5KFairEnlargeDef
set_option autoImplicit false
noncomputable section
namespace R5KFairEnlarge
open Function
open R5KFairOrdinal (Z digit small num upper large num_mem small_mem upper_mem large_mem raw img)
variable {n m : ℕ} {f g : Fam}

def Realizes (P : Env → Z → Prop) := ∃ f, ObjF f ∧ ∀ s z, z ∈ f s ↔ P s z
variable {P Q : Env → Z → Prop}
theorem Realizes.iff (h : Realizes P) (e : ∀ s z, P s z ↔ Q s z) : Realizes Q := by
  obtain ⟨f,j,u⟩ := h; exact ⟨_,j,fun s z => (u s z).trans (e s z)⟩
theorem Realizes.or (h : Realizes P) (j : Realizes Q) : Realizes (fun s z => P s z ∨ Q s z) := by
  obtain ⟨f,a,u⟩ := h; obtain ⟨g,b,v⟩ := j
  exact ⟨_,a.join b,fun s z => ZFSet.mem_union.trans (or_congr (u s z) (v s z))⟩
theorem Realizes.and {p} (h : Realizes P) (j : Def p) : Realizes (fun s z => P s z ∧ p s) := by
  obtain ⟨f,a,u⟩ := h
  exact ⟨_,a.guard j,fun s z => ZFSet.mem_sep.trans (and_congr (u s z) Iff.rfl)⟩
theorem Realizes.ex (h : Realizes P) : Realizes (fun s z => ∃ x, P (push x s) z) := by
  obtain ⟨f,a,u⟩ := h; exact ⟨_,a.bind,by simp only [mem_pack,u,implies_true]⟩

theorem ObjF.fold (h : ObjF f) (T : Env → Z → Z → Prop)
    (a : ∀ r, Ren r → ∀ u, ObjF u → Realizes (fun s => T (r s) (u s))) :
    Realizes (fun s z => ∃ x ∈ f s, T s x z) := by
  obtain ⟨_,j⟩ := h
  induction j generalizing T with
  | base b t =>
    obtain ⟨v,e⟩ := Ren.tail.term b t
    have d := (a _ Ren.tail _ (.base b (.var 0))).and (Def.lt b (.var 0) v)
    rw [← e] at d
    have k : Realizes (fun s z => ∃ i < get b t s, T s (digit b i) z) := by
      apply d.ex.iff; intro s z
      exact ⟨fun ⟨x,j,y⟩ => ⟨x b,y,j⟩,fun ⟨i,j,y⟩ => ⟨fun _ => i,y,j⟩⟩
    cases b
    · apply k.iff; intro s z; simp only [comp_apply,show digit false = num from rfl,num_mem]
      constructor
      · rintro ⟨i,j,y⟩; exact ⟨_,⟨i,j,rfl⟩,y⟩
      rintro ⟨_,⟨i,j,rfl⟩,y⟩; exact ⟨_,j,y⟩
    have low := a _ Ren.tail _ (.base false (.var 0))
    apply (low.ex.or k).iff; intro s z
    constructor
    · rintro (⟨x,h⟩|⟨i,l,h⟩)
      · exact ⟨num (x false),(upper_mem _ _).mpr (.inl ((small_mem _).mpr ⟨_,rfl⟩)),h⟩
      exact ⟨upper i,(upper_mem _ _).mpr (.inr ⟨_,l,rfl⟩),h⟩
    rintro ⟨x,m,h⟩; rcases (upper_mem _ _).mp m with j|⟨i,l,rfl⟩
    · obtain ⟨i,rfl⟩ := (small_mem _).mp j; exact .inl ⟨fun _ => i,h⟩
    exact .inr ⟨i,l,h⟩
  | one h _ => apply (a _ Ren.id _ ⟨_,h⟩).iff; simp
  | join _ _ ih jh =>
    apply ((ih T a).or (jh T a)).iff; intro s z; simp only [ZFSet.mem_union]; grind
  | guard d _ ih =>
    apply ((ih T a).and d).iff; intro s z; simp only [condSet,ZFSet.mem_sep]; grind
  | bind _ ih =>
    apply (ih (fun s => T (tail s)) (fun _ e => a _ (Ren.tail.comp e))).ex.iff
    intro s z; simp only [mem_pack,show ∀ x, tail (push x s) = s from fun _ => rfl]; grind

theorem Realizes.exact {u : Fam} (h : Realizes (fun s z => z ∈ u s)) : ObjF u := by
  obtain ⟨f,j,t⟩ := h; rwa [← show f = u from funext fun s => ZFSet.ext (t s)]

theorem ObjF.image (h : ObjF f) (T : Env → Z → Z)
    (a : ∀ r, Ren r → ∀ u, ObjF u → ObjF (fun s => T (r s) (u s))) :
    ObjF (fun s => img (T s) (f s)) := by
  apply Realizes.exact
  apply (h.fold (fun s x z => T s x = z) ?_).iff (fun _ _ => (R5KFairOrdinal.img_mem ..).symm)
  exact fun r e u j => ⟨_,(a r e u j).one,fun _ _ => ZFSet.mem_singleton.trans eq_comm⟩

theorem ObjF.flatten (h : ObjF f) : ObjF (fun s => ZFSet.sUnion (f s)) := by
  apply Realizes.exact
  apply (h.fold (fun _ x z => z ∈ x) ?_).iff (fun _ _ => ZFSet.mem_sUnion.symm)
  exact fun _ _ _ j => ⟨_,j,fun _ _ => Iff.rfl⟩

theorem ObjF.sep (h : ObjF f) (T : Env → Z → Prop)
    (a : ∀ r, Ren r → ∀ u, ObjF u → Def (fun s => T (r s) (u s))) :
    ObjF (fun s => ZFSet.sep (T s) (f s)) := by
  apply Realizes.exact
  apply (h.fold (fun s x z => z = x ∧ T s x) ?_).iff (by simp [ZFSet.mem_sep])
  exact fun r e u j => ⟨_,j.one.guard (a r e u j),fun _ _ => ZFSet.mem_sep.trans
    (and_congr ZFSet.mem_singleton Iff.rfl)⟩

end R5KFairEnlarge
