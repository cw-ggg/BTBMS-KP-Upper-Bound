import OrdinalBridge.Payments.Seeds

/-! Regression tests on the actual two-column obstruction and on the full
23-column startup, with a fixed physical source before the next script. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair.Incoming
open OmegaY YNext.TreeBook
open Projection (text work Shared)
open IBLP.Shift (R)
noncomputable section
variable {K E P N : ℕ} {G : Frame} {w : ℕ → List ℕ}

def ceiling (K E N : ℕ) := extra K E N * (K+1)

theorem rebuild (g : Grid G K P w) (l : G.width≤N) (E : ℕ) :
    ∃ X z, IBLP.Path (IBLP.Shift.F (ceiling K E N)) X ∧ R X<R (IBLP.Shift.F (ceiling K E N)) ∧
      Grid G K E z ∧ Board X (text z G.width) 1 ∧ Source X (text z G.width) := by
  let z (x : ℕ) := (w x).map (paint K E N)
  have grid : Grid G K E z := fun x h => (g x h).duplicate (h.trans_le l) rfl rfl
  have low (i) (h : i∈text z G.width) : i<ceiling K E N := by
    obtain ⟨x,_,u⟩ := List.mem_flatMap.mp h
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp u
    exact paint_lt _ _ _ _
  have pos : 0<ceiling K E N := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have f := insert_many low []
  rw [e] at f ⊢
  obtain ⟨Y,p,q,s⟩ := initial d 1
  obtain ⟨X,u,v,b⟩ := s.play f 0
  exact ⟨X,z,p.trans u.path,v.trans q,grid,b.reserve (s.valid.trans u.path)⟩

theorem prepared_any (K r E : ℕ) (h : 0<K) :
    ∃ X G z, IBLP.Path (IBLP.Shift.F (ceiling K E 23)) X ∧ R X<R (IBLP.Shift.F (ceiling K E 23)) ∧
      Prepared G K r ∧ Grid G K E z ∧ Board X (text z 23) 1 ∧
      ∀ {H : Frame} {n : ℕ} (e : YNext.TreeBook.Edits K n G H) (m : ℕ),
        ∃ Y Z w, IBLP.Path X Y ∧ R Y<R X ∧ Trace E e Y z Z w ∧ Grid H K E w ∧
          Board Z (text w H.width) (m+1) := by
  obtain ⟨G,⟨e⟩,b⟩ := startup h r
  obtain ⟨_,_,_,play⟩ := horizontal K E 23 r
  obtain ⟨_,_,_,_,_,_,g,_⟩ := play e 0
  obtain ⟨X,z,p,q,f,t,s⟩ := rebuild g b.width.le E
  refine ⟨X,G,z,p,q,b,f,by rw [b.width] at t;exact t,?_⟩
  intro H n e m
  obtain ⟨Y,l,u,y⟩ := s.fund (work e+m)
  rw [Nat.add_assoc] at y
  obtain ⟨Z,w,v,a,d,_⟩ := replay e f (s.valid.trans l) y
  exact ⟨Y,Z,w,l,u,v,a,d⟩

theorem shared_paid :
    ∃ (G : Frame) (e : YNext.TreeBook.Edits 2 0 («begin» 2 0 2) G) (p : Push G 2 0 1 1),
      ¬Shared G 0 1 1 ∧ ∃ X, IBLP.Path (IBLP.Shift.F (mark 2 0 2 2)) X ∧
        R X<R (IBLP.Shift.F (mark 2 0 2 2)) ∧ ∀ m, ∃ Y Z w,
          IBLP.Path X Y ∧ R Y<R X ∧ Trace 0 (e.thenDo (.step le_rfl p)) Y (startWord 2 0 2 0) Z w ∧
          Grid (extend G 0 1 1) 2 0 w ∧ Board Z (text w G.width) (m+1) := by
  obtain ⟨G,⟨e⟩,p,h⟩ := Projection.shared_fails
  obtain ⟨X,u,v,g⟩ := horizontal 2 0 2 0
  exact ⟨G,e,p,h,X,u,v,g (e.thenDo (.step le_rfl p))⟩

#print axioms rebuild
#print axioms prepared_any
#print axioms shared_paid
end
end WeakRelay.LinkFair.Incoming
