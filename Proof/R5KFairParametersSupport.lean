import R5KFairParametersGap

/-! The parameters are real support, independent of any accessibility
hypothesis. Accessibility itself forces support to be empty. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairParameters
open R5KFairCompile
open R5KLowerRestart.FairRun (X)
open R5KFairFamilies (letters)
variable {w : World} {x y z : Obj} {p : Lane}

theorem avail_iff : Avail w y ↔ ∀ x, member x y → Avail w x := by
  refine ⟨fun a _ m => down a m,?_⟩
  intro h
  obtain ⟨z,a,e⟩ := represent (columns y) h
  exact (extensional (a := z) (b := y) e) ▸ a

theorem path_iff : Avail w (path p x) ↔ Avail w x ∧ Active w p := by
  induction p with
  | nil => simp [path,Active]
  | cons c p ih => rw [path,wrap_avail,ih]; unfold Active; simp only [List.mem_cons]; grind

theorem Image.available_iff (e : Image y z p) : Avail w z ↔ Avail w y ∧
    ((∃ x, member x y) → Active w p) := by
  constructor
  · intro h
    have g (x) (m : member x y) := path_iff.mp (down h ((e _).mpr ⟨_,m,rfl⟩))
    refine ⟨avail_iff.mpr fun x m => (g x m).1,?_⟩
    rintro ⟨x,m⟩; exact (g x m).2
  rintro ⟨a,b⟩
  apply avail_iff.mpr
  intro t m
  obtain ⟨x,r,rfl⟩ := (e _).mp m
  exact path_avail (b ⟨_,r⟩) (down a r)

theorem acc_avail (w : World) (h : Acc member y) : Avail w y := by
  induction h with
  | intro _ _ ih => exact avail_iff.mpr ih

theorem acc_empty (h : Acc member y) : y.2 = [] := by
  obtain ⟨_,v,_⟩ := R5KLowerRestart.FairRun.graph.pair 0
  let w : World := ⟨v,∅,by simp,∅,0⟩
  have a := acc_avail w h
  cases e : y.2 with
  | nil => rfl
  | cons x xs => exact (Finset.notMem_empty x (a _ (by rw [e]; exact List.mem_cons_self))).elim

theorem acc_fixed (h : Acc member y) (f : X → X) : shift f y = y := by
  exact Prod.ext rfl (show y.2.map f = y.2 by rw [acc_empty h]; rfl)

theorem nonempty_support (w : World) (f : X → X) (t : X) (a : t ∈ w.S) (m : f t ≠ t) :
    ∃ z, Avail w z ∧ Image (atom 0) z [some (0,[t])] ∧ shift f z ≠ z := by
  let p : Lane := [some (0,[t])]
  have ap : Active w p := by simp [p,Active,Avail,a]
  obtain ⟨z,h,e⟩ := family (R5KFairFamilies.zero_ready w 2) ap
  refine ⟨z,h,e,?_⟩
  have mem : t ∈ z.2 := by
    by_contra no
    let u : World := ⟨w.d,w.S.erase t,fun _ j => w.below _ (Finset.mem_of_mem_erase j),w.A,w.L⟩
    have b : Avail u z := fun i j => Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,h i j⟩
    have b' := (e.available_iff.mp b).2 ⟨_,(omega_iff _).mpr ⟨0,rfl⟩⟩
    exact (Finset.notMem_erase _ _) (b' _ List.mem_cons_self t List.mem_cons_self)
  intro eq
  have l := congrArg Prod.snd eq
  change z.2.map f = z.2 at l
  apply m
  generalize z.2 = xs at l mem
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.cons.injEq] at l
    rcases List.mem_cons.mp mem with rfl|j
    · exact l.1
    exact ih l.2 j


theorem actual_move (q : ℕ) : ∃ w v f z t, Keep w v q f ∧ Avail w z ∧
    Image (atom 0) z [some (0,[t])] ∧ Image (atom 0) (shift f z) [some (0,[f t])] ∧
    shift f z ≠ z ∧ ¬Acc member z := by
  obtain ⟨p,d,l,_,e⟩ := R5KLowerRestart.FairRun.graph.pair q
  let w : World := ⟨d,{p.val},by simpa using l,{0},q⟩
  have a : p.val ∈ w.S := Finset.mem_singleton_self _
  obtain ⟨v,f,k,_,r,_⟩ := R5KFairCompile.reflect (q := q) a e 0
  have h := v.below _ (k.mem (whole a))
  rw [r] at h
  obtain ⟨z,b,j,u⟩ := nonempty_support w f p.val a h.ne
  exact ⟨w,v,f,z,p.val,k,b,j,j.move k (R5KFairFamilies.zero_ready w 2) b
    (by simp [Active,Avail,a]),u,fun ac => u (acc_fixed ac _)⟩


open OmegaY.PTO.Gap.Thin

theorem double_column (a : Avail w x) (b : Avail w y) :
    ∃ z, Avail w z ∧ (Acc member x → Acc member y → Acc member z) ∧
      ∀ v g q, Keep w v q g → Avail v (shift g z) ∧
        ∀ d, member d (shift g z) ↔ ∃ u, member u (shift g x) ∧ Graph.Double rel d u (shift g y) := by
  have r : Active w [some y] := by simpa [Active] using b
  obtain ⟨z,h,e⟩ := family a r
  refine ⟨z,h,fun u t => e.acc u (by simpa using t),fun v g q k => ⟨available k h,fun d => ?_⟩⟩
  rw [e.move k a h r d]
  refine exists_congr fun u => and_congr Iff.rfl ?_
  change wrap (some (shift g y)) u = d ↔ Graph.Double rel d u (shift g y)
  constructor
  · rintro rfl t; change member t _ ↔ _; rw [wrap_mem,Option.some.injEq,eq_comm (a := shift g y)]
  intro m
  apply extensional; intro t; rw [wrap_mem,Option.some.injEq,eq_comm (a := shift g y)]
  exact (m t).symm

end R5KFairParameters
