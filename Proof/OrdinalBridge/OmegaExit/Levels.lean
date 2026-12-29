import OrdinalBridge.OmegaExit.Point
import OrdinalBridge.OmegaExit.Pair

/-! 任意长的同根二周期列。第二带的首坐标计层，末坐标计装饰。 -/
set_option autoImplicit false
namespace OmegaExit
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR OmegaY.PTO OmegaY.Keys Ordinal OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi
open Next (Root)
open Forest (attach tail_step join_eq)
noncomputable section
variable {V Y : Diagram} {C : Root} {α : Ordinal.{0}}
variable {X : Type} [LinearOrder X] [WellFoundedLT X] [Countable X] {W : Bands 2 2 X} {x y t : X} {q : Key 2 X}
local notation "rk" => typein ((· < ·) : X → X → Prop)

def Level (C : Root) (W : Bands 2 2 X) (t : X) :=
  ∀ {x y q}, Guard W x y q → t < x → (↑t : WithTop X) ≤ q 0 →
  ∀ {V : Diagram}, 0 < V.length → R V < rk x → Path D (V ++ C.body V.length) → R (V ++ C.body V.length) < rk x

theorem Level.base (c : FitsRoot C) : Level C W t := fun s _ _ => c s.closed

theorem Guard.add (s : Guard W x y q) (l : α < rk x) (tx : t < x) : rk t + α < rk x := by
  have c := isPrincipal_add_omega0_opow (rk x)
  rw [s.closed.1] at c
  exact c ((typein_lt_typein _).mpr tx) l

theorem Level.attach (c : Level C W t) (s : Guard W x y q) (tx : t < x) (lo : (↑t : WithTop X) ≤ q 0)
    (v : 0 < V.length) (a : R V < rk x) (py : Path D Y) (l : R Y < rk x)
    (fund : ∀ u, rk u = rk t + R Y → pair t u < q)
    (p : Path D (append C V Y)) : R (append C V Y) < rk x := by
  induction e : R Y using WellFoundedLT.induction generalizing x y q V Y with
  | ind α ih =>
    by_cases ny : Y = []
    · subst Y
      simp only [append,Forest.attach,List.map_nil,List.append_nil] at p ⊢
      exact c s tx lo v a p
    have h := s.add l tx
    obtain ⟨u,eu⟩ := typein_surj _ (h.trans (typein_lt_type _ _))
    obtain ⟨b,eb⟩ := typein_surj _ (a.trans (typein_lt_type _ _))
    have tu : t ≤ u := not_lt.mp fun d => (le_self_add.trans_eq eu.symm).not_gt ((typein_lt_typein _).mpr d)
    obtain ⟨z,bz,uz,zx,g⟩ := s.freeze ((typein_lt_typein _).mp (eb.trans_lt a)) tu
      ((typein_lt_typein _).mp (eu.trans_lt h)) (fund u eu)
    have b' := eb.symm.trans_lt ((typein_lt_typein _).mpr bz)
    have steps := tail_step (C.nz _) py ny p
    rw [expand_lim (sound030.ofPath p) (steps 0).1]
    refine lt_of_le_of_lt (Ordinal.iSup_le_iff.mpr ?_) ((typein_lt_typein _).mpr zx)
    intro n
    obtain ⟨r,w⟩ := (steps n).2
    have pn := p.next (n+2) ((sound030.ofPath p).always _)
    unfold append at pn ⊢
    rw [w] at pn ⊢
    have sy := sound030.ofPath py
    have down : R (op Y (n+2)) < R Y := step_lt sy ⟨ny,n+2,rfl⟩
    have l' := (down.trans_le (le_add_self.trans_eq eu.symm)).trans ((typein_lt_typein _).mpr uz)
    have fund' (d) (m : rk d = rk t + R (op Y (n+2))) : pair t d < pair t u :=
      pair_mono _ ((typein_lt_typein _).mp (m.trans_lt ((add_lt_add_right down _).trans_eq eu.symm)))
    exact (series_bound v b' (fun h k j => ih _ (down.trans_eq e) g (tu.trans_lt uz) le_rfl
      h k (py.next _ (sy.always _)) l' fund' j rfl) _ pn).le

theorem Level.repeat (c : Level C W t) (s : Guard W x y (axis 1 t)) (tx : t < x)
    (v : 0 < V.length) (a : R V < rk x) (r : Rows (V ++ C.body V.length))
    (path : ∀ i, Path D ((socket V (C.body V.length) r (C.nz _)).rep i)) (n : ℕ) :
    R ((socket V (C.body V.length) r (C.nz _)).rep n) < rk x := by
  let d := socket V (C.body V.length) r (C.nz _)
  induction n with
  | zero =>
    change R [] < _
    rw [rank_empty]
    exact (show 0 ≤ R V from bot_le).trans_lt a
  | succ n ih =>
    have m := path (n+1)
    change Path D (d.rep (n+1)) at m
    change R (d.rep (n+1)) < _
    rw [d.rep_next,show d.join (d.rep n) = append C V (d.rep n) from join_eq r _ _] at m ⊢
    exact c.attach s tx le_rfl v a (path n) ih (fun _ _ => pair_axis ..) m

def next (C : Root) : Root where
  body u := C.body u ++ [⟨2,[0,1,u+1,u+(C.body u).length+1],[]⟩]
  nz := by intro u;simp
  move := by
    intro u n f l
    have e := congrArg List.length (C.move l)
    rw [List.length_map] at e
    have h : f (u+(C.body u).length+1) = u+n+(C.body (u+n)).length+1 := by
      rw [l.high _ (by omega)];omega
    simp only [List.map_append,List.map_cons,List.map_nil,C.move l,pushLine,l.zero,l.one,l.next,h]

def arm2 (C : Root) (V : Diagram) := [Line.mk 2 [0,1,V.length+1,(V ++ C.body V.length).length+1] []]

theorem arm_head (C : Root) (V : Diagram) : Forest.Head (V.length+1) (V.length+1)
    (V ++ C.body V.length).length (arm2 C V) := .pair _ _

theorem grow (C : Root) (V : Diagram) : V ++ (next C).body V.length = (V ++ C.body V.length) ++ arm2 C V := by
  simp only [next,arm2,List.length_append,List.append_assoc]

theorem Level.next {u : X} (c : Level C W t) (lt : t < u) : Level (OmegaExit.next C) W u := by
  intro x y q s ux lo V v a p
  have h : axis 1 t < q := ⟨0,fun i h => (Fin.not_lt_zero i h).elim,(WithTop.coe_lt_coe.mpr lt).trans_le lo⟩
  obtain ⟨z,b,tz,zx,g⟩ := s.price a (lt.trans ux) h
  rw [grow] at p ⊢
  have r := (sound030.ofPath (p.trans (Path.append _ _))).rows
  let d := socket V (C.body V.length) r (C.nz _)
  have u' := sound030.ofPath p
  have path (i : ℕ) : Path D (d.rep i) := by
    match i with
    | 0 => exact Path.ofPrefix List.nil_prefix
    | 1 =>
      rw [d.rep_next,show d.rep 0 = [] from rfl,Link.join_empty]
      exact p.trans (Path.append _ _)
    | n+2 =>
      have w := p.next (n+2) (u'.always _)
      rw [Forest.head_op (arm_head C V) (C.nz _) r p] at w
      exact w
  rw [expand_lim u' (Forest.head_pos (arm_head C V))]
  refine lt_of_le_of_lt (Ordinal.iSup_le_iff.mpr ?_) ((typein_lt_typein _).mpr zx)
  intro n
  rw [Forest.head_op (arm_head C V) (C.nz _) r p]
  exact (c.repeat g tz v b r path _).le

#print axioms Level.base
#print axioms Guard.add
#print axioms Level.attach
#print axioms Level.repeat
#print axioms grow
#print axioms Level.next
end
end OmegaExit
