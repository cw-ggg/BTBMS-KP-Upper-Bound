import R5KCollapseTurn

/-! A change of mark is strict even after zero program steps. -/
set_option autoImplicit false
namespace R5KCollapse
open BTBMS QB QB.History QB.History.Phys Price
variable {G : Stage} {T U : Tape} {z : Site} {j a b t x y n : ℕ} {E : Forest}

def Ready (G : Stage) (x : ℕ) (E : Forest) : Prop := ∃ T z t j,
  E = forest T (j+1) ∧ Good T (j+1) ∧ Board T G z t x ∧ Link T mark j t

def Working (G : Stage) (x n : ℕ) (E : Forest) : Prop := ∃ T z t j,
  E = forest T (j+1) ∧ Good T (j+1) ∧ Board T G z t x ∧ Crew T t n j

theorem Ready.start (h : Ready G x E) (std : IsStd E) (n : ℕ) :
    ∃ F, NonemptyReach E F ∧ Working G x (n+1) F := by
  obtain ⟨T,z,t,j,rfl,g,d,s⟩ := h
  obtain ⟨U,i,l,k,u,p⟩ := refill std g s n
  exact ⟨_,p,U,z,t,i,rfl,u,d.left l s.lt,k⟩

theorem Working.step {H : Stage} (h : Working G x (n+1) E) (std : IsStd E) (r : Turn G H) :
    ∃ F, NonemptyReach E F ∧ Working H (r.old x) n F := by
  obtain ⟨T,z,t,j,rfl,g,d,s⟩ := h
  obtain ⟨U,w,v,i,e,c,u,p⟩ := r.advance std g d s
  exact ⟨_,p,U,w,v,i,rfl,u,e,c⟩

theorem Working.switch (h : Working G x (n+1) E) (std : IsStd E) (u : x < G.width) (l : y < x) :
    ∃ F, NonemptyReach E F ∧ Ready G y F := by
  obtain ⟨T,z,t,j,rfl,g,d,crew⟩ := h
  have s := crew.pop.1
  have jt := s.lt
  have tx := d.early _ u
  obtain ⟨S,a⟩ := read std g s
  have st := a.path.reach.std std
  obtain ⟨U,v⟩ := expose st a.good (a.inherit (d.strong _ u le_rfl)) (help_fits j)
    help_mark (Nat.zero_lt_succ 0)
  have oldBoard := (d.left a.left jt).left v.left jt
  have next : Board U G z j y := by
    refine ⟨fun _ ha => (d.early _ ha).trans jt,fun e => oldBoard.path e,
      fun k e => oldBoard.all k e,fun i k => v.saved le_rfl (a.inherit (d.weak i k)),?_⟩
    intro i _ k
    exact v.inherit (a.left.link (d.all (k.trans_lt l) u) (tx.trans jt))
  have fresh := v.image.send jt (a.left.link (d.strong _ u le_rfl) jt)
  rw [lift_fixed (mark_fits _),show shift (z x) (j-z x) (z x) = j by simp [shift]; omega] at fresh
  have le : shift (z x) (j-z x) t + 1 ≤ j + 1*(j-z x) := by simp [shift,tx.le]; omega
  exact ⟨_,a.path.reach.then_pos (pos_trans v.path (trim le (v.path.reach.std st))),
    U,z,j,_,rfl,fun _ e => v.good _ (e.trans_le le),next,fresh⟩

theorem Ready.ne (h : Ready G x E) : E ≠ Tree.empty := by
  obtain ⟨_,_,_,_,rfl,_⟩ := h
  simp [forest_succ,Tree.empty]

end R5KCollapse
