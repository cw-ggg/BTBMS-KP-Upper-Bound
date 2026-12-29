import R5KCollapseSwitch
import R5KUpperPhysical

/-! The two-name initial graph at a proof-dependent seed. -/
set_option autoImplicit false
namespace R5KCollapse
open BTBMS QB QB.History QB.History.Phys Price

def startTape (n : ℕ) : Tape
  | 0 => []
  | i+1 => [(i,Price.top (n+1))]

theorem start_good (n : ℕ) : Good (startTape n) 3 := by
  rintro (_|i) _
  · exact ⟨.inl rfl,by simp [startTape],.nil⟩
  exact ⟨.inr ⟨_,[],rfl⟩,by simp [startTape,top_fits],by simp [startTape]⟩

theorem start_path (n : ℕ) : NonemptyReach (R4Forest.child (n+2)) (forest (startTape n) 3) := by
  rw [R5KUpper.seed_child]
  exact (block_spare (n+1)).reach.then_pos (.single (expand_base (n+1) 2))

structure Initial (G : Stage) (n : ℕ) : Prop where
  width : G.width = 2
  first : ∀ {a b p}, G.reg a b p → p ≤ Price.top (n+1)

theorem init {G : Stage} {n : ℕ} (h : Initial G n) :
    ∃ E, NonemptyReach (R4Forest.child (n+2)) E ∧ Ready G 1 E := by
  let T := startTape n
  let P := Price.top (n+1)
  have g : Good T 3 := start_good n
  have a := start_path n
  have s := a.reach.std (R4Forest.child_spec _).2.1
  have e : T 2 = [] ++ (1,P) :: [] := rfl
  have w := lower_line s g e (mark_top n) (mark_fits 2)
  have seam := stitch g e (mark_fits 2) (by simp)
  obtain ⟨U,r,k⟩ := expand_copies (A := [(1,mark)]) seam.lt seam.good
    (by simp [mark_fits]) 2
  have v : Good U 4 := r.good seam
  have two : Link U mark 2 1 := by
    have x := (r.2 0 (by decide)).1
    simp only [Nat.zero_mul,Nat.add_zero,moved_zero] at x
    exact .one (by rw [x]; simp) (by decide) le_rfl
  have one : Link U P 1 0 := .one (by rw [r.1 1 (by decide)]; exact List.mem_cons_self)
    (by decide) le_rfl
  have three : Link U mark 3 2 := by
    have t := List.mem_map_of_mem (f := moved 1 1) seam.sends
    rw [show moved 1 1 (1,mark) = (2,mark) by simp [moved,shift,lift_fixed (mark_fits 1)]] at t
    exact .one (by rw [show 3 = 2+1*(2-1) by decide,(r.2 1 (by decide)).1];exact t)
      (by decide) le_rfl
  let z : Site := ⟨⟨id,Function.injective_id⟩,Iff.rfl⟩
  have m : Link U mark 1 0 := one.weaken (mark_top n).le
  have both : ∀ i, i < G.width → Link U mark 2 (z i) := by
    intro i hi
    rw [h.width] at hi
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact two.trans m
    exact two
  have board : Board U G z 2 1 := by
    refine ⟨fun i u => (both _ u).lt,?_,?_,fun i u => (both i u).weaken help_mark.le,
      fun i u _ => both i u⟩
    · intro i j p hp
      obtain ⟨u,b,_⟩ := G.valid hp
      rw [h.width] at b
      rw [show i = 0 by omega,show j = 1 by omega]
      have l := (tag_lt z).monotone (h.first hp)
      rw [tag_top] at l
      exact one.weaken l
    · intro i j u b
      rw [h.width] at b
      rw [show i = 0 by omega,show j = 1 by omega]
      exact m
  exact ⟨forest U 4,a.reach.then_pos (w.reach.then_pos (.single k)),U,z,2,3,rfl,v,board,three⟩

end R5KCollapse
