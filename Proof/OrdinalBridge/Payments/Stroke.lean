import OrdinalBridge.Payments.Splice
import YNext.TreeSentinel

/-! Simulation through a whole upstream Stroke and a finite Travel. The cost
of a splice uses the original leaf counts and does not depend on the witness
chosen during the preceding horizontal payments. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair.Incoming
open OmegaY YNext.TreeBook
open OmegaY.PTO (old)
open YNext.TreeBook.Table.Ledger (Travel)
open Projection (Walk text work read)
open IBLP.Shift (R)
noncomputable section
variable {E P N K n m c x y u r d v : ℕ} {F G H : Frame} {s a : Row}
  {L M : List ℕ} {z w : ℕ → List ℕ} {X Y Z : IBLP.Diagram}

theorem Column.count (t : Column F K E x 1 L) (o : F.Ordered) (h : x<F.width) :
    L.length=(F.leaves x).card := by
  have rd {s L} (t : Walk F x s L) : (read s L).Nodup ∧ (read s L).length=L.length := by
    induction t with
    | done => exact ⟨.nil,rfl⟩
    | @more a i A b t ih =>
      rw [Projection.read,List.nodup_cons,List.length_cons,ih.2,List.length_cons]
      exact ⟨⟨fun e => (Row.lt_bump a i).not_ge ((t.contains o h).mp e).1,ih.1⟩,rfl⟩
  have f : (read 1 (decode K L)).toFinset = F.leaves x := by
    ext s
    rw [List.mem_toFinset,t.walk.contains o h]
    exact ⟨And.right,fun g => ⟨o.positive h g,g⟩⟩
  rw [←f,List.toFinset_card_of_nodup (rd t.walk).1,(rd t.walk).2,decode,List.length_map]

def size (F : Frame) (c u : ℕ) := ((List.range' c (u-c)).map (fun x => (F.leaves x).card)).sum

theorem Grid.size_eq (g : Grid F K E z) (o : Sound F K) (l : u<F.width) (h : c<u) :
    (part z c (u-c)).length = size F c u := by
  rw [part,List.length_flatMap,size]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  obtain ⟨_,b⟩ := List.mem_range'_1.mp hx
  have t : x<F.width := by omega
  exact (g x t).count o.toOrdered t

theorem Grid.weaken (g : Grid F K P z) (l : E≤P) : Grid F K E z := by
  intro x h
  have sub {s L} (t : Column F K P x s L) : Column F K E x s L := by
    induction t with
    | done => exact .done
    | more a b e _ ih =>
      exact .more a ((Nat.add_le_add_right (Nat.mul_le_mul_right _ l) _).trans b) e ih
  exact sub (g _ h)

def costStroke (p : Stroke F G K c u a) := work p.align.edit + (size F c u + work p.edit)

def Spliced (p : Stroke F G K c u a) (E N : ℕ) (X : IBLP.Diagram) (z : ℕ → List ℕ)
    (Z : IBLP.Diagram) (w : ℕ → List ℕ) :=
  ∃ B C q t, Trace (extra K E N) p.align.edit X z B q ∧ Grid p.middle K (extra K E N) q ∧
    Runs B C (size F c u) ∧ Grid (paste F p.middle c u a) K E t ∧
    (∀ i, t (old c u i)=q i) ∧ (∀ i, c ≤ i → i < u → t i=(z i).map (paint K E N)) ∧
    (∃ k, Board C (text t G.width) k) ∧ Trace E p.edit C t Z w ∧ (∀ i, i<u → w i=t i)

theorem Spliced.runs {p : Stroke F G K c u a} (t : Spliced p E N X z Z w) :
    Runs X Z (costStroke p) := by
  obtain ⟨_,_,_,_,q,_,b,_,_,_,_,r,_⟩ := t
  exact .join q.runs (.join b r.runs)

/-- The alignment is executed before the splice, and all repairs after it. -/
theorem stroke (p : Stroke F G K c u a) (bd : G.width≤N) (f : Grid F K (extra K E N) z)
    (s : IBLP.Path IBLP.D X) (b : Board X (text z F.width) (costStroke p+m)) :
    ∃ Z w, Spliced p E N X z Z w ∧ Grid G K E w ∧ Board Z (text w G.width) m := by
  rw [costStroke,Nat.add_assoc,Nat.add_assoc] at b
  obtain ⟨B,q,h,g,v,_⟩ := replay p.align.edit f s b
  obtain ⟨t,k,e,l,y⟩ := paste_pay p.align (p.edit.width.symm.trans_le bd) f g
  rw [f.size_eq p.align.orig.toSound p.uw p.cu] at y
  obtain ⟨C,r,d⟩ := y.play (s.trans h.runs.path) v
  obtain ⟨Z,w,j,o,b',a'⟩ := replay p.edit k ((s.trans h.runs.path).trans r.path) d
  exact ⟨Z,w,⟨B,C,q,t,h,g,r,k,e,l,⟨_,by rw [p.edit.width];exact d⟩,j,a'⟩,o,b'⟩

/-- Each full vertical step strictly increases the width before any release. -/
theorem wider (p : Stroke F G K c u a) : F.width<G.width := by
  rw [p.size]; have := p.cu;omega

theorem travel_le (p : Travel K F G) : F.width≤G.width := by
  induction p with
  | refl => exact le_rfl
  | step h => exact h.width
  | thenDo _ _ i j => exact i.trans j

def budget (K E N x : ℕ) := E + (N-x)*((K+1)^N+1)

theorem budget_step (p : Stroke F G K c u a) (bd : G.width≤N) :
    extra K (budget K E N G.width) N ≤ budget K E N F.width := by
  have r := wider p
  have w := Nat.mul_le_mul_right ((K+1)^N+1) (show N-G.width+1 ≤ N-F.width by omega)
  rw [Nat.succ_mul] at w
  unfold extra pool budget
  omega

/-- A physical itinerary retaining the intermediate diagrams and all splice
certificates, including when an alignment uses a non-leftmost column. -/
inductive Route (K E N : ℕ) : Frame → IBLP.Diagram → (ℕ → List ℕ) →
    Frame → IBLP.Diagram → (ℕ → List ℕ) → ℕ → Prop where
  | stay {F : Frame} {X : IBLP.Diagram} {z : ℕ → List ℕ} : Route K E N F X z F X z 0
  | step {F G : Frame} {X Y : IBLP.Diagram} {z w : ℕ → List ℕ} {c u : ℕ} {a : Row}
      (p : Stroke F G K c u a) : Spliced p (budget K E N G.width) N X z Y w →
      Route K E N F X z G Y w (costStroke p)
  | join {F G H : Frame} {X Y Z : IBLP.Diagram} {z w t : ℕ → List ℕ} {i j : ℕ} :
      Route K E N F X z G Y w i → Route K E N G Y w H Z t j → Route K E N F X z H Z t (i+j)

theorem Route.runs (t : Route K E N F X z G Y w n) : Runs X Y n := by
  induction t with
  | stay => exact .nil
  | step _ h => exact h.runs
  | join _ _ a b => exact .join a b

theorem travel (p : Travel K F G) (bd : G.width≤N) (E : ℕ) :
    ∃ n, ∀ {X z m}, Grid F K (budget K E N F.width) z → IBLP.Path IBLP.D X →
      Board X (text z F.width) (n+m) → ∃ Y w, Route K E N F X z G Y w n ∧
        Grid G K (budget K E N G.width) w ∧ Board Y (text w G.width) m := by
  induction p with
  | refl => exact ⟨0,fun f _ t => ⟨_,_,.stay,f,by simpa using t⟩⟩
  | step p =>
    refine ⟨costStroke p,?_⟩
    intro X z m f s t
    obtain ⟨Y,w,v,g,r⟩ := stroke p bd (f.weaken (budget_step p bd)) s t
    exact ⟨Y,w,.step p v,g,r⟩
  | thenDo _ q a b =>
    obtain ⟨i,l⟩ := a ((travel_le q).trans bd)
    obtain ⟨j,u⟩ := b bd
    refine ⟨i+j,?_⟩
    intro X z m f s t
    rw [Nat.add_assoc] at t
    obtain ⟨Y,w,v,g,r⟩ := l f s t
    obtain ⟨Z,w',v',g',r'⟩ := u g (s.trans v.runs.path) r
    exact ⟨Z,w',.join v v',g',r'⟩

#print axioms Grid.size_eq
#print axioms Spliced.runs
#print axioms stroke
#print axioms budget_step
#print axioms Route.runs
#print axioms travel
end
end WeakRelay.LinkFair.Incoming
