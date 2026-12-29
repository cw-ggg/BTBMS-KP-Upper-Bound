import R4TbmsRepeat
/- Adapted from round3/tbms/GroveArm.lean for variable exit coordinates. -/

/-! Retain a supplier branch through decorated starred blocks. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal OneY.PairPTO TBMS.PTO
open Nested
open Forest (attach After join_eq tail_step)
open More (body_band Bands)
open scoped Ordinal
noncomputable section
variable {δ : Bands}
variable {offset : ℕ}
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v : X} {I J S T : Finset X}
  {k q j t u a b h : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
variable {m P o F H : Key} {d c e i : ℕ}

theorem Layer.graft {y' : X} (w : Layer δ W k q ρ m t u y z T B o offset) (l : Scale L q ρ)
    (len : o.size = m.size+1) (p : Sub m F) (e : W.edge (ρ m.size) y' z) :
    Layer δ W k q ρ F t u y' z T B o offset := by
  induction w with
  | init => simp [Nested.blank,Key.size] at len
  | bundle ent valid _ _ _ _ _ _ =>
    cases ent with
    | global => simp [Nested.blank,Key.size] at len
    | localAt _ r => have := r.len;simp [Key.size,Key.add] at len;unfold Key.size at *;omega
  | tip h _ =>
    cases h with
    | first | pair => simp [Nested.blank,Key.size] at len
    | triple => rw [p.1] at *;exact .tip (.triple _ _ _ (by assumption)) (l.floor e)
  | @knot m P o a b d t u y z B r h _ _ =>
    have := r.len
    cases h with
    | one | two => simp [Key.size,Key.add] at len;unfold Key.size at *;omega
    | three _ _ j =>
      have eq : P.size+1=m.size := by simp [Key.size,Key.add] at len;unfold Key.size;omega
      exact .knot (r.more p) (.three _ _ j) (by rwa [eq]) (l.floor e)
  | add _ c r b ih _ => exact .add (ih len p e) c r b

theorem Layer.split (w : Layer δ W k q ρ m t u y z T B o offset) (l : Scale L q ρ) (j : Live o P a b) :
    (o = P.add a (u+1) (u+1) ∧ t = a ∧ b = u+1 ∧ offset = 0 ∧ Layer δ W k q ρ P a u y z T B o 0) ∨
    (Live m P a b ∧ W.edge (ρ (P.size+1)) y z) := by
  induction w with
  | init => exact j.not_empty.elim
  | bundle ent valid _ _ _ e _ _ =>
    cases ent with
    | global => exact j.not_empty.elim
    | localAt _ r =>
      have t := (j.raise r).1
      obtain ⟨d,g⟩ := t
      exact .inr ⟨⟨_,g⟩,l.down g.len e⟩
  | tip h e =>
    cases h with
    | first | pair => exact j.not_empty.elim
    | triple m t u h =>
      rcases j.cases with ⟨rfl,rfl,rfl⟩|g
      · exact .inl ⟨rfl,rfl,rfl,rfl,.tip (.triple _ _ _ h) e⟩
      exact g.not_empty.elim
  | knot r g e w =>
    cases g with
    | one | two =>
      have t := j.raise r
      exact .inr ⟨t.1,l.down (Nat.succ_le_succ t.2) e⟩
    | three _ _ h =>
      rcases j.cases with ⟨rfl,rfl,rfl⟩|g
      · exact .inl ⟨rfl,rfl,rfl,rfl,.knot (Sub.refl _) (.three _ _ h) e w⟩
      have t := g.raise r
      exact .inr ⟨t.1,l.down (Nat.succ_le_succ t.2) e⟩
  | add _ c r b ih _ =>
    rcases ih j with ⟨g,rfl,f,rfl,w⟩|g
    · exact .inl ⟨g,rfl,f,rfl,.add w c r b⟩
    exact .inr g

inductive Arm (δ : Bands) (W : Static L ((· < ·) : X → X → Prop)) (k q : ℕ) (ρ : ℕ → ℕ) (P : Key) (a u : ℕ) (z : X) :
    Key → ℕ → X → Finset X → Diagram → Prop
  | root {y : X} {S : Finset X} {B : Diagram} : a ≤ u →
      Layer δ W k q ρ P a u y z S B (P.add a (u+1) (u+1)) 0 → Arm δ W k q ρ P a u z (P.add a (u+1) (u+1)) (u+1) z S B
  | next {m o : Key} {y v : X} {t : ℕ} {S T : Finset X} {B A : Diagram} {shift : ℕ} : Arm δ W k q ρ P a u z m t y S B →
      Layer δ W k q ρ m t (u+B.length) y v T A o shift → Below S v → W.edge (ρ (P.size+1)) y v →
      Arm δ W k q ρ P a u z o (u+B.length+1+shift) v (S ∪ T) (B ++ A)

theorem Arm.mem (r : Arm δ W k q ρ P a u z m t y S B) : z ∈ S := by
  induction r with
  | root _ w => exact w.mem
  | next _ _ _ _ ih => exact Finset.mem_union_left _ ih

theorem Arm.high (r : Arm δ W k q ρ P a u z m t y S B) (e : W.edge (ρ (P.size+1)) y v) : W.edge (ρ (P.size+1)) z v := by
  induction r with
  | root => exact e
  | next _ _ _ g ih => exact ih (W.trans g e)

theorem Arm.range (w : Arm δ W k q ρ P a u z m t y S B) : a ≤ u ∧ u < t ∧ t ≤ u+B.length := by
  induction w with
  | root l w => have := List.length_pos_iff.mpr w.nz;omega
  | next _ w _ _ ih => have := w.inside;rw [List.length_append];omega

theorem Seat.split (s : Seat δ W k q ρ x m t y I V) (l : Scale L q ρ) (j : Live m P a b) :
    ∃ U B z T, V = U ++ B ∧ b = U.length+1 ∧ Arm δ W k q ρ P a U.length z m t y T B ∧ T ⊆ I := by
  induction s with
  | base => exact j.not_empty.elim
  | @push m o t y v S T V B shift s w g ih =>
    rcases w.split l j with ⟨rfl,rfl,rfl,rfl,w'⟩|⟨j',e⟩
    · exact ⟨V,B,v,T,rfl,rfl,.root s.bounds.2.1 w',Finset.subset_union_right⟩
    obtain ⟨U,A,z,J,rfl,b',r,i⟩ := ih j'
    rw [List.length_append] at w ⊢
    rw [List.append_assoc]
    exact ⟨U,A ++ B,z,J ∪ T,rfl,b',.next r w (fun _ hj => g _ (i hj)) e,Finset.union_subset_union i le_rfl⟩

theorem Arm.put (r : Arm δ W k q ρ P a u z o t y S B) (s : Seat δ W k q ρ x m a v I V)
    (l : Scale L q ρ) (len : V.length = u) (p : Sub P m) (e : W.edge (ρ P.size) v z) (b : Below I z) :
    Seat δ W k q ρ x o t y (I ∪ S) (V ++ B) := by
  subst u
  induction r with
  | root _ w => exact s.push (w.graft l rfl p e) b
  | next r w g _ ih =>
    rw [←List.append_assoc,←Finset.union_assoc,←List.length_append] at *
    exact ih.push w (Finset.forall_mem_union.mpr ⟨fun _ hj => (b _ hj).trans (g _ r.mem),g⟩)

theorem Arm.move {f : ℕ → ℕ} {n : ℕ} (r : Arm δ W k q ρ P a u z m t y S B)
    (l : Lift f u n) (p : Safe (Clear f) P) (j : P.move f = P) (lo : f a ≤ u+n) :
    Arm δ W k q ρ P (f a) (u+n) z (m.move f) (f t) y S (B.map (pushLine f)) ∧ Safe (Clear f) m := by
  induction r with
  | root a' w =>
    obtain ⟨c,s⟩ := w.move l p
    rw [Key.move_add,j,l.next] at c ⊢
    exact ⟨.root lo c,s⟩
  | @next m o y v t S T B A shift r w b e ih =>
    have l' : Lift f (u+B.length) n := ⟨l.zero,l.one,l.mono,fun i hi => l.high _ (by omega)⟩
    obtain ⟨c,s⟩ := w.move l' ih.2
    rw [l'.high (u+B.length+1+shift) (by omega),show u+B.length+1+shift+n=u+B.length+n+1+shift by omega]
    rw [List.map_append,show u+B.length+n=u+n+B.length by omega] at *
    exact ⟨by simpa only [List.length_map] using Arm.next ih.1 (by simpa only [List.length_map] using c) b e,s⟩

#print axioms Seat.split
#print axioms Arm.move

open StepUp (RowOK)
theorem Layer.band (w : Layer δ W k q ρ m t u y z T B o offset) (lo : b ≤ u+1) (g : Safe (CleanAt a b) m)
    (p : 0 < t) (l : b ≤ t ∨ o.size = m.size+1) (len : V.length = u)
    (path : Path IBLP.D (V ++ B)) : Safe (CleanAt a b) o ∧ ∀ r ∈ B, RowOK a b r := by
  induction w generalizing V with
  | init => omega
  | bundle ent valid _ _ _ _ _ _ =>
    cases ent with
    | global => omega
    | localAt _ r =>
      have low := l.resolve_right (by have := r.len;simp only [Key.size,Key.add,List.length_cons] at *;omega)
      exact ⟨(g.sub r.tail).add _ _ (.inr lo),body_band low len valid.1 path⟩
  | tip h _ =>
    cases h with
    | first => omega
    | pair =>
      refine ⟨g,?_⟩
      simp only [List.forall_mem_singleton]
      exact ⟨by simp,fun _ => g.1⟩
    | triple =>
      refine ⟨Safe.add (m:=⟨_,[]⟩) ⟨g.1,by simp⟩ _ _ (.inr lo),?_⟩
      simp only [lead,List.forall_mem_singleton]
      exact ⟨by simp,fun _ => g.1⟩
  | knot r h _ _ =>
    cases h with
    | one =>
      refine ⟨(g.sub r.tail).add _ _ (.inr lo),?_⟩
      simp only [List.forall_mem_singleton];exact StepUp.row_three ..
    | two =>
      have h := l.resolve_right (by have := r.len;simp only [Key.size,Key.add,List.length_cons] at *;omega)
      refine ⟨g.sub r,?_⟩
      simp only [List.forall_mem_singleton];exact ⟨by simp,fun _ => .inr h⟩
    | three =>
      refine ⟨(g.sub r).add _ _ (.inr lo),?_⟩
      simp only [List.forall_mem_singleton];exact ⟨by simp,fun _ => g.use r⟩
  | @add m o d t u y z v S T J B A Y shift shift₂ r w _ mY i j =>
    rw [←List.append_assoc] at path
    obtain ⟨gg,ok⟩ := i lo g p l len (path.trans (Path.append _ _))
    have eq : (V ++ B).length = u+B.length := by rw [List.length_append,len]
    rw [←eq] at path ⊢
    have pre : Path IBLP.D (V ++ B ++ A) := by
      rw [attach,←List.append_assoc] at path;exact path.trans (Path.append _ _)
    have aok := (j (by omega) gg (by omega) (.inl (by omega)) eq pre).2
    refine ⟨gg,List.forall_mem_append.mpr ⟨ok,?_⟩⟩
    intro e he
    exact (decoration mY.1 (sound030.ofPath pre).rows w.nz (by omega) e he).elim (aok e) id

theorem Arm.band (w : Arm δ W k q ρ P a u z m t y S B) (ha : Low P a) (len : V.length = u)
    (path : Path IBLP.D (V ++ B)) : Safe (CleanAt a (u+1)) m ∧ ∀ r ∈ B, RowOK a (u+1) r := by
  induction w with
  | root _ w =>
    exact w.band le_rfl ⟨.inl ha.1,fun _ hs => .inl (ha.2 _ hs).2.2⟩ (by have := ha.1;omega) (.inr rfl) len path
  | next r w _ _ i =>
    rw [←List.append_assoc] at path
    obtain ⟨g,b⟩ := i (path.trans (Path.append _ _))
    have p := r.range
    have a := w.band (by omega) g (by omega) (.inl p.2.1) (by rw [List.length_append,len]) path
    exact ⟨a.1,List.forall_mem_append.mpr ⟨b,a.2⟩⟩

#print axioms Arm.band
end
end OrdinalBridge.TbmsLower.Higher.Multi.R4Tbms
