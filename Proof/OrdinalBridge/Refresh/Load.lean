import OrdinalBridge.Refresh.Hold

/-! At every strict decrease of the second block, obtain an entirely new
word with a repeatable source, while keeping the smaller second block. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair.Refresh
open IBLP IBLP.WF030 IBLP.Shift YNext
variable {V X Y Z : Diagram} {d : ℕ}

theorem loaded (h : J <+: V) (d : ℕ) :
    Held V (V ++ fan 2 3 (V.length+1) (d+3)) [d+2] 2 := by
  let z := V.length+1
  let X := V ++ fan 2 3 z (d+3)
  have g : Cluster X 2 3 z (d+3) := append_fan _ _ _ _ _ rfl
  have lo : 6 ≤ V.length := h.length_le
  have v : V <+: X := List.prefix_append _ _
  have j := h.trans v
  have b : line X 3 = line J 3 := lineInitial j (by decide) (by decide)
  have e : Qedge X 2 3 := Qedge.lift (X:=J) ⟨by decide,by decide,rfl⟩ j
  have hi := g.endAt
  have m : 3 < z := by unfold z;omega
  have p : Pair X (z+(d+1)) 2 3 z (d+2) := by
    refine ⟨e,by rw [b];exact le_rfl,⟨m,by omega,by rw [g.main];rfl⟩,by omega,?_,by rw [g.main];exact le_rfl⟩
    intro i q
    exact ⟨g.pos,by omega,g.main,fun k u => g.leaves k (by omega)⟩
  have a (i) (l : i < d+3) : Under X z (z+i+1) := by
    exact Under.one ⟨by omega,by omega,by rw [g.leaves i l];rfl⟩
  change Held V X [d+2] 2
  exact ⟨z+(d+1),z,z+(d+2)+1,v,by unfold z;omega,by omega,by omega,.cons p .nil,
    .snoc (.snoc .nil (by omega) (by omega) (a (d+1) (by omega)))
      (by omega) (by omega) (a (d+2) (by omega))⟩

theorem fresh (py : Path D Y) (p : Path D (attach Y)) (pz : Path D Z) (ne : Z ≠ [])
    (lt : R Z < R Y) (d : ℕ) :
    ∃ X, Path (attach Y) X ∧ R X < R (attach Y) ∧ Held (attach Z) X [d+1] 1 ∧
      Ready (attach Z) X [d+1] := by
  have f := refresh py p pz ne lt (d+1)
  have h := loaded (first pz ne) d
  obtain ⟨X,t,r,h'⟩ := h.insert (L:=[]) (M:=[]) (p.trans f) (j:=d+1) le_rfl
  have o := f.trans t
  have a : R X < R (attach Y) := by
    rcases pathCases f with e|w
    · rw [e];exact r
    exact r.trans (des_lt (sound030.ofPath p) w)
  exact ⟨X,o,a,h'.reserve (M:=[d+1]) (N:=[]) (p.trans o)⟩

theorem arbitrary (py : Path D Y) (p : Path D (attach Y)) (pz : Path D Z) (ne : Z ≠ [])
    (lt : R Z < R Y) (L : List ℕ) :
    ∃ X, Path (attach Y) X ∧ R X < R (attach Y) ∧ Held (attach Z) X L 1 ∧
      Ready (attach Z) X L := by
  let d := L.foldr max 0
  have m (i) (l : i ∈ L) : i < d+1 := by
    apply Nat.lt_succ_of_le
    change i ≤ L.foldr max 0
    induction L with
    | nil => contradiction
    | cons j L ih =>
      rcases List.mem_cons.mp l with rfl|w
      · exact le_max_left ..
      exact (ih w).trans (le_max_right ..)
  obtain ⟨X,t,r,_,s⟩ := fresh py p pz ne lt d
  obtain ⟨U,u,v,w⟩ := s.play (Incoming.insert_many m []) 0
  exact ⟨U,t.trans u.path,v.trans r,w.reserve (s.valid.trans u.path)⟩

#print axioms loaded
#print axioms fresh
#print axioms arbitrary
end WeakRelay.LinkFair.Refresh
