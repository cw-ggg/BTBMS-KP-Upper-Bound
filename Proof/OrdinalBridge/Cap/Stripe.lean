import OrdinalBridge.Cap.Branch

/-! Verify the actual mark and centre conditions of the copied band. -/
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
open StepUp (RowOK)

theorem decoration (p : Path IBLP.D Y) (r : Rows (V ++ B)) (nz : B ≠ []) (lo : b ≤ V.length+1) :
    ∀ w ∈ (attach V.length B Y), w ∈ B ∨ RowOK a b w := by
  rw [attach,←Forest.rename r nz]
  intro w hw
  rcases List.mem_append.mp hw with g|g
  · exact .inl g
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp g
  obtain ⟨i,l,rfl⟩ := List.mem_iff_getElem.mp hd
  have e : IBLP.line Y (i+1) = Y[i] := by rw [IBLP.line,Nat.add_sub_cancel,List.getElem?_eq_getElem l];rfl
  have s := sound030.ofPath p
  rw [←e]
  exact .inr (StepUp.row_decoration _ _ _ lo (Nat.zero_lt_succ i) ⟨s.rows _ (by omega) l,
    (s.indexed _ (by omega) l).window,(clean p).kinds _ (get_mem (by omega) l)⟩)


def CleanAt (a b i : ℕ) := i < a ∨ b ≤ i

theorem Tree.band (w : Tree W k q ρ m t u y z T B o) (lo : b ≤ u+1) (g : Safe (CleanAt a b) m)
    (p : 0 < t) (l : b ≤ t ∨ o.size = m.size+1) (len : V.length = u)
    (path : Path IBLP.D (V ++ B)) : Safe (CleanAt a b) o ∧ ∀ r ∈ B, RowOK a b r := by
  induction w generalizing V with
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
  | @add m o d t u y z v S T J B A Y r w _ mY i j =>
    rw [←List.append_assoc] at path
    obtain ⟨gg,ok⟩ := i lo g p l len (path.trans (Path.append _ _))
    have eq : (V ++ B).length = u+B.length := by rw [List.length_append,len]
    rw [←eq] at path ⊢
    have pre : Path IBLP.D (V ++ B ++ A) := by
      rw [attach,←List.append_assoc] at path;exact path.trans (Path.append _ _)
    have aok := (j (by omega) gg (by omega) (.inl lo) eq pre).2
    refine ⟨gg,List.forall_mem_append.mpr ⟨ok,?_⟩⟩
    intro e he
    exact (decoration mY.1 (sound030.ofPath pre).rows w.nz (by omega) e he).elim (aok e) id

theorem Spine.band (w : Spine W k q ρ P a u z m t y S B) (ha : Low P a) (len : V.length = u)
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
theorem beam_eq (V B : Diagram) (a n : ℕ) : StepUp.beamSeries V B a n = BranchCheck.blocks V B a (V.length+1) n := by
  induction n generalizing V B a with
  | zero => rfl
  | succ n ih =>
    have eq : StepUp.nextAddr V B a = BranchCheck.move V B a (V.length+1) := by
      funext i;unfold StepUp.nextAddr BranchCheck.move;split_ifs <;> omega
    rw [StepUp.beamSeries,BranchCheck.blocks,ih,eq,List.length_append];congr 1;omega


theorem Local.active_pos (g : Local P a b d t V.length o A) (p : 0 < b) : 0 < (active (V ++ A)).pivot := by
  cases g <;> rw [lastLine] <;> exact p

theorem Local.step (g : Local P a b d t (V ++ B).length o A) (eq : b = V.length+1)
    (l : a ≤ V.length) (bd : b ≤ d) (dt : d ≤ t) (ht : t ≤ (V ++ B).length) (p : Path IBLP.D (V ++ B ++ A))
    (ok : ∀ r ∈ B, RowOK a (V.length+1) r) (n : ℕ) :
    op (V ++ B ++ A) (n+2) = BranchCheck.blocks V B a t (n+1) := by
  cases g with
  | one =>
    rw [eq] at p ⊢
    rw [←beam_eq];exact StepUp.beam_step V B a (StepUp.beam_band _ _ _ ok) p _
  | two =>
    rw [eq] at p ⊢
    exact BranchCheck.step (k:=none) p l (by omega) ht (by simp) ok n
  | three =>
    rw [eq] at p ⊢
    exact BranchCheck.step (k:=some d) p l (by omega) ht (by simp;omega) ok n

#print axioms Spine.band
#print axioms Local.step
end
end OrdinalBridge.TbmsLower.Higher.Multi.Nested
