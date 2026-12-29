import OrdinalBridge.Cap.WoodPay

/-! Split the open path at the selected supplier, then graft or move the copied path. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Nested
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open Forest (attach After join_eq tail_step)
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F H : Key} {d c e i : ℕ}

theorem Live.cases (l : Live (m.add c e i) P a b) : (P = m ∧ a = c ∧ b = e) ∨ Live m P a b := by
  obtain ⟨d,l⟩ := l
  rcases l.cases with ⟨rfl,rfl,rfl,_⟩|l
  · exact .inl ⟨rfl,rfl,rfl⟩
  exact .inr ⟨_,l⟩

theorem Live.raise (l : Live (m.add c e i) P a b) (r : Use o m c e d) : Live o P a b ∧ P.size ≤ m.size := by
  rcases l.cases with ⟨rfl,rfl,rfl⟩|⟨j,l⟩
  · exact ⟨⟨_,r⟩,le_rfl⟩
  exact ⟨⟨_,l.more r.tail⟩,l.len.le⟩

theorem Live.tail (l : Live m P a b) : Sub P m := by obtain ⟨_,r⟩ := l;exact r.tail

theorem Live.not_empty (l : Live ⟨h,[]⟩ P a b) : False := by
  obtain ⟨_,r⟩ := l;exact Nat.not_lt_zero _ r.len

theorem Tree.graft {y' : X} (w : Tree W k q ρ m t u y z T B o) (l : Scale L q ρ)
    (len : o.size = m.size+1) (p : Sub m F) (e : W.edge (ρ m.size) y' z) :
    Tree W k q ρ F t u y' z T B o := by
  induction w with
  | tip h _ =>
    cases h with
    | first | pair => simp [blank,Key.size] at len
    | triple => rw [p.1] at *;exact .tip (.triple _ _ _ (by assumption)) (l.floor e)
  | @knot m P o a b d t u y z B r h _ _ =>
    have := r.len
    cases h with
    | one | two => simp [Key.size,Key.add] at len;unfold Key.size at *;omega
    | three _ _ j =>
      have eq : P.size+1=m.size := by simp [Key.size,Key.add] at len;unfold Key.size;omega
      exact .knot (r.more p) (.three _ _ j) (by rwa [eq]) (l.floor e)
  | add _ c r b ih _ => exact .add (ih len p e) c r b

theorem Tree.split (w : Tree W k q ρ m t u y z T B o) (l : Scale L q ρ) (j : Live o P a b) :
    (o = P.add a (u+1) (u+1) ∧ t = a ∧ b = u+1 ∧ Tree W k q ρ P a u y z T B o) ∨
    (Live m P a b ∧ W.edge (ρ (P.size+1)) y z) := by
  induction w with
  | tip h e =>
    cases h with
    | first | pair => exact j.not_empty.elim
    | triple m t u h =>
      rcases j.cases with ⟨rfl,rfl,rfl⟩|g
      · exact .inl ⟨rfl,rfl,rfl,.tip (.triple _ _ _ h) e⟩
      exact g.not_empty.elim
  | knot r g e w =>
    cases g with
    | one | two =>
      have t := j.raise r
      exact .inr ⟨t.1,l.down (Nat.succ_le_succ t.2) e⟩
    | three _ _ h =>
      rcases j.cases with ⟨rfl,rfl,rfl⟩|g
      · exact .inl ⟨rfl,rfl,rfl,.knot (Sub.refl _) (.three _ _ h) e w⟩
      have t := g.raise r
      exact .inr ⟨t.1,l.down (Nat.succ_le_succ t.2) e⟩
  | add _ c r b ih _ =>
    rcases ih j with ⟨g,rfl,f,w⟩|g
    · exact .inl ⟨g,rfl,f,.add w c r b⟩
    exact .inr g

inductive Spine (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) (P : Key) (a u : ℕ) (z : X) :
    Key → ℕ → X → Finset X → Diagram → Prop
  | root {y : X} {S : Finset X} {B : Diagram} : a ≤ u →
      Tree W k q ρ P a u y z S B (P.add a (u+1) (u+1)) → Spine W k q ρ P a u z (P.add a (u+1) (u+1)) (u+1) z S B
  | next {m o : Key} {y v : X} {t : ℕ} {S T : Finset X} {B A : Diagram} : Spine W k q ρ P a u z m t y S B →
      Tree W k q ρ m t (u+B.length) y v T A o → Below S v → W.edge (ρ (P.size+1)) y v →
      Spine W k q ρ P a u z o (u+B.length+1) v (S ∪ T) (B ++ A)

theorem Spine.mem (r : Spine W k q ρ P a u z m t y S B) : z ∈ S := by
  induction r with
  | root _ w => exact w.mem
  | next _ _ _ _ ih => exact Finset.mem_union_left _ ih

theorem Spine.high (r : Spine W k q ρ P a u z m t y S B) (e : W.edge (ρ (P.size+1)) y v) : W.edge (ρ (P.size+1)) z v := by
  induction r with
  | root => exact e
  | next _ _ _ g ih => exact ih (W.trans g e)

theorem Spine.range (w : Spine W k q ρ P a u z m t y S B) : a ≤ u ∧ u < t ∧ t ≤ u+B.length := by
  induction w with
  | root l w => have := List.length_pos_iff.mpr w.nz;omega
  | next _ w _ _ ih => have := List.length_pos_iff.mpr w.nz;rw [List.length_append];omega

theorem Site.split (s : Site W k q ρ x m t y I V) (l : Scale L q ρ) (j : Live m P a b) :
    ∃ U B z T, V = U ++ B ∧ b = U.length+1 ∧ Spine W k q ρ P a U.length z m t y T B ∧ T ⊆ I := by
  induction s with
  | base => exact j.not_empty.elim
  | @push m o t y v S T V B s w g ih =>
    rcases w.split l j with ⟨rfl,rfl,rfl,w'⟩|⟨j',e⟩
    · exact ⟨V,B,v,T,rfl,rfl,.root s.bounds.2.1 w',Finset.subset_union_right⟩
    obtain ⟨U,A,z,J,rfl,b',r,i⟩ := ih j'
    rw [List.length_append] at w ⊢
    rw [List.append_assoc]
    exact ⟨U,A ++ B,z,J ∪ T,rfl,b',.next r w (fun _ hj => g _ (i hj)) e,Finset.union_subset_union i le_rfl⟩

theorem Spine.put (r : Spine W k q ρ P a u z o t y S B) (s : Site W k q ρ x m a v I V)
    (l : Scale L q ρ) (len : V.length = u) (p : Sub P m) (e : W.edge (ρ P.size) v z) (b : Below I z) :
    Site W k q ρ x o t y (I ∪ S) (V ++ B) := by
  subst u
  induction r with
  | root _ w => exact s.push (w.graft l rfl p e) b
  | next r w g _ ih =>
    rw [←List.append_assoc,←Finset.union_assoc,←List.length_append] at *
    exact ih.push w (Finset.forall_mem_union.mpr ⟨fun _ hj => (b _ hj).trans (g _ r.mem),g⟩)

theorem Spine.move {f : ℕ → ℕ} {n : ℕ} (r : Spine W k q ρ P a u z m t y S B)
    (l : Lift f u n) (p : Safe (Clear f) P) (j : P.move f = P) (lo : f a ≤ u+n) :
    Spine W k q ρ P (f a) (u+n) z (m.move f) (f t) y S (B.map (pushLine f)) ∧ Safe (Clear f) m := by
  induction r with
  | root a' w =>
    obtain ⟨c,s⟩ := w.move l p
    rw [Key.move_add,j,l.next] at c ⊢
    exact ⟨.root lo c,s⟩
  | @next m o y v t S T B A r w b e ih =>
    have l' : Lift f (u+B.length) n := ⟨l.zero,l.one,l.mono,fun i hi => l.high _ (by omega)⟩
    obtain ⟨c,s⟩ := w.move l' ih.2
    rw [List.map_append,l'.next,show u+B.length+n=u+n+B.length by omega] at *
    exact ⟨by simpa only [List.length_map] using Spine.next ih.1 (by simpa only [List.length_map] using c) b e,s⟩

#print axioms Site.split
#print axioms Spine.move
end
end OrdinalBridge.TbmsLower.Higher.Multi.Nested
