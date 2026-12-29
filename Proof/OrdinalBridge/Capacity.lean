import OrdinalBridge.DecorRank
import OrdinalBridge.CellRanks

/-! Obtaining a full range of standard tails from a single reachable controller. -/
set_option autoImplicit false
namespace OrdinalBridge.Graft
open IBLP IBLP.WF030 IBLP.Shift Ordinal TbmsLower
open scoped Ordinal
noncomputable section
variable {X Y Z : Diagram}

theorem successor_path (py : Path D Y) (pz : Path D Z) (lt : R Z < R Y) :
    ∃ W, Path Y W ∧ W ≠ [] ∧ (active W).pivot = 0 ∧ W.dropLast = Z := by
  obtain ⟨W,d,h⟩ := realizes py (Order.succ_le_iff.mpr lt)
  have nw : W ≠ [] := by
    intro e; rw [e,rank_empty] at h; exact (Order.lt_succ (R Z)).not_ge (h.ge.trans bot_le)
  have pw := py.trans d
  have s := sound030.ofPath pw
  have t : (active W).pivot = 0 := by
    by_contra e
    have pos := Nat.pos_of_ne_zero e
    have l : R Z < R W := h.symm ▸ (Order.lt_succ (R Z))
    rw [expand_lim s pos] at l
    obtain ⟨i,b⟩ := Ordinal.lt_iSup_iff.mp l
    exact b.not_ge (Order.lt_succ_iff.mp ((step_lt s ⟨nw,i+2,rfl⟩).trans_eq h))
  refine ⟨W,d,nw,t,TR.same_rank (pw.trans (.ofPrefix (List.dropLast_prefix _))) pz ?_⟩
  rw [succ_eq s nw t] at h
  exact Order.succ_injective h

/-- The reachable diagrams include every finite repetition of the same exponent. -/
def Room (X Y : Diagram) : Prop := ∀ n, Path D (many X Y n)

theorem room_of_lt (nx : X ≠ []) (py : Path D Y) (p : Path D (graft X Y))
    (pz : Path D Z) (lt : R Z < R Y) : Room X Z := by
  obtain ⟨W,d,nw,t,rfl⟩ := successor_path py pz lt
  exact many_path nx nw (py.trans d) (path_down py p d) t

theorem many_left (X Y : Diagram) (n : ℕ) : many (graft X Y) Y n = many X Y (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [many,ih]; rfl

theorem Room.tail (h : Room X Y) (py : Path D Y) (pz : Path D Z) (le : R Z ≤ R Y) :
    Room (graft X Y) Z := by
  rcases le.eq_or_lt with eq|lt
  · have := TR.same_rank pz py eq
    subst Z; exact fun n => by rw [many_left]; exact h _
  exact room_of_lt (graft_ne X Y) py (h 2) pz lt

theorem closed_step (p : Path D (closedTop X)) (n : ℕ) :
    op (closedTop X) (n+1+2) = graft X (op (closedTop X) (n+2)) := by
  have e : X ++ Ladder.block X 1 = closedTop X := by simp [Ladder.block,closedTop,after]
  rw [←e] at p ⊢
  have q : Path D (X ++ Ladder.block X 0) := by
    rw [Ladder.block_next] at p
    exact p.trans (Path.append _ _)
  have r := (sound030.ofPath q).rows
  rw [Ladder.block_op p r (n+1),Ladder.block_op p r n,Link.rep_next _ (n+2),
    ←Ladder.decor_join r,decor_zero]

theorem closed_room (nx : X ≠ []) (p : Path D (closedTop X)) (py : Path D Y)
    (h : R Y < R (closedTop X)) : Room X Y := by
  have v : 0 < (active (closedTop X)).pivot := by
    rw [closedTop,lastLine]; exact Nat.zero_lt_succ _
  have s := sound030.ofPath p
  rw [expand_lim s v] at h
  obtain ⟨n,t⟩ := Ordinal.lt_iSup_iff.mp h
  have g := p.next (n+1+2) (s.always _)
  rw [closed_step p] at g
  exact room_of_lt nx (p.next (n+2) (s.always _)) g py t

def write (X : Diagram) : List Diagram → Diagram
  | [] => X
  | Y::ys => write (graft X Y) ys

def weight : List Diagram → Ordinal.{0}
  | [] => 0
  | Y::ys => ω ^ R Y + weight ys

def Descending (ys : List Diagram) : Prop :=
  ys.Pairwise fun Y Z => R Z ≤ R Y

theorem write_path {ys : List Diagram} (p : Path D X) (ordered : Descending ys)
    (h : ∀ Y ∈ ys, Path D Y ∧ Room X Y) : Path D (write X ys) := by
  induction ys generalizing X with
  | nil => exact p
  | cons Y ys ih =>
    obtain ⟨py,space⟩ := h Y (by simp)
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp ordered
    exact ih (space 1) tail fun Z m => by
      obtain ⟨pz,_⟩ := h Z (List.mem_cons_of_mem Y m)
      exact ⟨pz,space.tail py pz (le Z m)⟩

theorem write_prefix (X : Diagram) (ys : List Diagram) : X <+: write X ys := by
  induction ys generalizing X with
  | nil => exact List.prefix_refl _
  | cons Y ys ih => exact (graft_prefix X Y).trans (ih _)

theorem write_rank {ys : List Diagram} {a : Ordinal.{0}} (nx : X ≠ [])
    (p : Path D (write X ys)) (terms : ∀ Y ∈ ys, Path D Y) (base : R X = eps a) :
    R (write X ys) = eps (a + weight ys) := by
  induction ys generalizing X a with
  | nil => simpa [write,weight]
  | cons Y ys ih =>
    have u : Path D (graft X Y) := p.trans (Path.ofPrefix (write_prefix _ _))
    have t := graft_rank nx (terms Y (by simp)) u base
    rw [weight,←add_assoc]
    exact ih (graft_ne _ _) p (fun z m => terms z (List.mem_cons_of_mem Y m)) t

theorem spectrum {ys : List Diagram} {a : Ordinal.{0}} (nx : X ≠ [])
    (p : Path D (closedTop X)) (base : R X = eps a) (ordered : Descending ys)
    (h : ∀ Y ∈ ys, Path D Y ∧ R Y < R (closedTop X)) :
    Path D (write X ys) ∧ R (write X ys) = eps (a + weight ys) := by
  have px : Path D X := p.trans ((Path.append (after X) _).trans (Path.append X _))
  have w := write_path px ordered fun Y m => ⟨(h Y m).1,closed_room nx p (h Y m).1 (h Y m).2⟩
  exact ⟨w,write_rank nx w (fun Y m => (h Y m).1) base⟩

#print axioms closed_step
#print axioms closed_room
#print axioms write_path
#print axioms spectrum
end
end OrdinalBridge.Graft
