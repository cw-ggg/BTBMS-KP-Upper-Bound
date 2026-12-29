import OrdinalBridge.Cap.Wood

/-! Transport a whole subtree and its live stack under one coordinate map. -/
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
structure Lift (f : ℕ → ℕ) (u n : ℕ) : Prop where
  zero : f 0 = 0
  one : f 1 = 1
  mono : Monotone f
  high : ∀ i, u < i → f i = i+n

variable {f : ℕ → ℕ} {n : ℕ}

def Clear (f : ℕ → ℕ) (h : ℕ) := ∀ i, h < i → f h < f i

theorem Lift.pos (l : Lift f u n) {i : ℕ} (hi : 0 < i) : 0 < f i :=
  Nat.zero_lt_one.trans_le (l.one.symm.trans_le (l.mono hi))

theorem Lift.next (l : Lift f u n) : f (u+1) = u+n+1 := by rw [l.high _ (by omega)];omega

theorem Lift.attach (l : Lift f u n) : (attach u B Y).map (pushLine f) =
    attach (u+n) (B.map (pushLine f)) Y := by
  have g : f ∘ (fun x => if x = 0 then u+1 else u+B.length+x) =
      fun x => if x = 0 then u+n+1 else u+n+B.length+x := by
    funext x;simp only [Function.comp_apply];split
    · exact l.next
    rw [l.high _ (by omega)];omega
  rw [Forest.attach,List.map_append,Forest.attach,List.length_map,List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply,pushLine,List.map_map,g]


def Slot.move (f : ℕ → ℕ) (s : Slot) : Slot := ⟨f s.a,f s.b,f s.d⟩
def Key.move (m : Key) (f : ℕ → ℕ) : Key := ⟨f m.h,m.slots.map (Slot.move f)⟩
@[simp] theorem Key.move_add : (m.add a b d).move f = (m.move f).add (f a) (f b) (f d) := rfl
@[simp] theorem Key.move_size : (m.move f).size = m.size := by simp [Key.move,Key.size]

theorem Use.move (l : Use m P a b d) (f : ℕ → ℕ) : Use (m.move f) (P.move f) (f a) (f b) (f d) :=
  ⟨congrArg f l.base,l.2.map (Slot.move f)⟩

def Safe (Q : ℕ → Prop) (m : Key) := Q m.h ∧ ∀ s ∈ m.slots, Q s.d
variable {Q : ℕ → Prop}
theorem Safe.sub (g : Safe Q m) (l : Sub o m) : Safe Q o :=
  ⟨by rw [l.1];exact g.1,fun _ h => g.2 _ (l.2.subset h)⟩
theorem Safe.add (g : Safe Q m) (a b : ℕ) (l : Q d) : Safe Q (m.add a b d) := by
  exact ⟨g.1,List.forall_mem_cons.mpr ⟨l,g.2⟩⟩
theorem Safe.use (g : Safe Q m) (l : Use m P a b d) : Q d := (g.sub l).2 _ (List.mem_cons_self ..)

theorem Lift.clear (l : Lift f u n) : Clear f (u+1) := by
  intro i hi;rw [l.next,l.high _ (by omega)];omega

theorem Tree.move (r : Tree W k q ρ m t u y z T B o) (l : Lift f u n) (p : Safe (Clear f) m) :
    Tree W k q ρ (m.move f) (f t) (u+n) y z T (B.map (pushLine f)) (o.move f) ∧ Safe (Clear f) o := by
  induction r with
  | tip a e =>
    cases a with
    | first =>
      refine ⟨?_,⟨l.clear,by simp⟩⟩
      simp only [Key.move,blank,pushLine,List.map_cons,List.map_nil,l.zero,l.one,l.next];exact .tip (.first _) e
    | pair h u a =>
      refine ⟨?_,p⟩
      simp only [Key.move,pushLine,List.map_cons,List.map_nil,l.zero,l.one,l.next];exact .tip (.pair _ _ (l.pos a)) e
    | triple m t u a =>
      refine ⟨?_,Safe.add (m:=⟨_,[]⟩) ⟨p.1,by simp⟩ _ _ l.clear⟩
      rw [Key.move_add]
      simp only [Key.move,lead,pushLine,List.map_cons,List.map_nil,l.zero,l.one,l.next]
      exact .tip (.triple _ _ _ (p.1 _ a)) e
  | @knot m P o a b d t u y z B use g e w =>
    have r := use.move f
    have e' : W.edge (ρ ((P.move f).size+1)) y z := by simpa using e
    cases g with
    | one =>
      refine ⟨?_,(p.sub use.tail).add _ _ l.clear⟩
      simp only [Key.move_add,pushLine,List.map_cons,List.map_nil,l.next];exact .knot r (.one _) e' w
    | two =>
      refine ⟨?_,p.sub use⟩
      simp only [Key.move_add,pushLine,List.map_cons,List.map_nil,l.next];exact .knot r (.two ..) e' w
    | three _ _ j =>
      refine ⟨?_,(p.sub use).add _ _ l.clear⟩
      simp only [Key.move_add,pushLine,List.map_cons,List.map_nil,l.next]
      exact .knot r (.three _ _ (p.use use _ j)) e' w
  | @add m o d t u y z v S T J B A Y r w b a i j =>
    have l' : Lift f (u+B.length) n := ⟨l.zero,l.one,l.mono,fun x hx => l.high x (by omega)⟩
    obtain ⟨r',p'⟩ := i l p
    have w' := (j l' p').1
    rw [l.next] at w'
    rw [List.map_append,l'.attach,show u+B.length+n=u+n+B.length by omega] at *
    exact ⟨by simpa only [List.length_map] using Tree.add r' (by simpa only [List.length_map] using w') b a,p'⟩


theorem Key.fixed (s : Low m (t+1)) (g : ∀ i, i ≤ t → f i = i) : m.move f = m := by
  have e : m.slots.map (Slot.move f) = m.slots := by
    refine Eq.trans (List.map_congr_left ?_) (List.map_id _)
    intro w hw
    obtain ⟨i,j,k⟩ := s.2 w hw
    simp only [id,Slot.move,g _ (by omega : w.a ≤ t),g _ (by omega : w.b ≤ t),g _ (by omega : w.d ≤ t)]
  rw [Key.move,e,g _ (Nat.le_of_lt_succ s.1)]

theorem Site.fixed (s : Site W k q ρ x m t y I V) (f : ℕ → ℕ) (g : ∀ i, i ≤ V.length → f i = i) :
    m.move f = m := by
  rcases s.bounds.2.2 with ⟨_,rfl⟩|⟨w,p⟩
  · simp [blank,Key.move,g _ (Nat.zero_le _)]
  exact Key.fixed (w.low p) (fun i hi => g i (hi.trans s.bounds.2.1))
theorem Tree.slide_copy (s : Site W k q ρ x m t y I V) (r : Tree W k q ρ m t V.length y z T B o) (N i : ℕ) :
    ∃ d, Tree W k q ρ m t (V.length+i*N) y z T (B.map (pushLine (slide (V.length+1) N i))) d := by
  let f := slide (V.length+1) N i
  have g : ∀ a, a ≤ V.length → f a = a := fun _ h => if_pos (by omega)
  have l : Lift f V.length (i*N) := ⟨g 0 (Nat.zero_le _),g 1 s.bounds.1,
    by intro a b ab;unfold f slide;split_ifs <;> omega,fun a ha => if_neg (by omega)⟩
  have hf : ∀ j, Clear f j := by intro j a ha;unfold f slide;split_ifs <;> omega
  have h := (r.move l ⟨hf _,fun _ _ => hf _⟩).1
  rw [s.fixed f g,g t s.bounds.2.1] at h
  exact ⟨_,h⟩
#print axioms Tree.move
#print axioms Tree.slide_copy
end
end OrdinalBridge.TbmsLower.Higher.Multi.Nested
