import OrdinalBridge.OmegaExit.Bough

/-! 第三周期行重复的是整幅含第一周期对的图，零映到这第二周期行，
原有的两枚星都随装饰搬动。 -/
set_option autoImplicit false
namespace OmegaExit
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR OmegaY.PTO OmegaY.Keys Ordinal OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi
open Next (Root)
open Forest (attach tail_step join_eq)
open scoped Ordinal
noncomputable section
variable {V Y : Diagram} {C : Root}
variable {X : Type} [LinearOrder X] [WellFoundedLT X] [Countable X] {W : Bands 2 2 X} {x y t : X}
local notation "rk" => typein ((· < ·) : X → X → Prop)

theorem Guard.cost (s : Guard W x y (axis 1 x)) (l : R Y < rk x) : OmegaExit.cost Y < rk x := by
  have h := s.closed.1
  have c := isPrincipal_add_omega0_opow (rk x)
  rw [h] at c
  exact c (((isNormal_opow one_lt_omega0).strictMono l).trans_eq h)
    ((one_lt_opow.mpr ⟨one_lt_omega0,((show 0 ≤ R Y from bot_le).trans_lt l).ne'⟩).trans_eq h)

theorem Level.control (c : Level C W t) (s : Guard W x y (axis 1 x)) (tx : t < x)
    (v : 0 < V.length) (a : R V < rk x) (py : Path D Y) (l : R Y < rk x)
    (p : Path D ((V ++ C.body V.length) ++ Forest.attach (V ++ C.body V.length).length
      (row (V.length+1) (V ++ C.body V.length).length) Y)) :
    R ((V ++ C.body V.length) ++ Forest.attach (V ++ C.body V.length).length
      (row (V.length+1) (V ++ C.body V.length).length) Y) < rk x := by
  have small := s.add (s.cost l) tx
  obtain ⟨u,hu⟩ := typein_surj _ (small.trans (typein_lt_type _ _))
  have ux := (typein_lt_typein _).mp (hu.trans_lt small)
  rw [←grow_add] at p ⊢
  exact c.add py hu.ge s ux (WithTop.coe_le_coe.mpr ux.le) v a p

def top (C : Root) (V : Diagram) :=
  let T := V ++ C.body V.length
  (T ++ row (V.length+1) T.length) ++ lead (V.length+1) (T.length+1) (T ++ row (V.length+1) T.length).length

theorem Level.top_bound (c : Level C W t) (s : Guard W x y (axis 1 x)) (tx : t < x)
    (v : 0 < V.length) (a : R V < rk x) (p : Path D (top C V)) : R (top C V) ≤ rk x := by
  let T := V ++ C.body V.length
  let A := row (V.length+1) T.length
  let H := lead (V.length+1) (T.length+1) (T ++ A).length
  have nz : A ≠ [] := List.cons_ne_nil _ _
  have head : Forest.Head (V.length+1) (T.length+1) (T ++ A).length H := .triple _ _ _ (by omega)
  change Path D (T ++ A ++ H) at p
  have r := (sound030.ofPath (p.trans (Path.append _ _))).rows
  let d := socket T A r nz
  have u := sound030.ofPath p
  have path (i : ℕ) : Path D (d.rep i) := by
    match i with
    | 0 => exact Path.ofPrefix List.nil_prefix
    | 1 =>
      rw [d.rep_next,show d.rep 0 = [] from rfl,Link.join_empty]
      exact p.trans (Path.append _ _)
    | n+2 =>
      have w := p.next (n+2) (u.always _)
      rw [Forest.head_op head nz r p] at w
      exact w
  have small (i : ℕ) : R (d.rep i) < rk x := by
    induction i with
    | zero => change R [] < _;rw [rank_empty];exact (show 0 ≤ R V from bot_le).trans_lt a
    | succ i ih =>
      have m := path (i+1)
      rw [d.rep_next,show d.join (d.rep i) = _ from join_eq r nz (d.rep i)] at m ⊢
      exact c.control s tx v a (path i) ih m
  change R (T ++ A ++ H) ≤ _
  rw [expand_lim u (Forest.head_pos head)]
  apply Ordinal.iSup_le_iff.mpr
  intro n
  rw [Forest.head_op head nz r p]
  exact (small _).le

theorem top_bound (W : Bands 2 2 X) (c : FitsRoot C) (v : 0 < V.length)
    (l : R V < rk W.p) (p : Path D (top C V)) : R (top C V) < rk W.p := by
  obtain ⟨t,et⟩ := typein_surj _ (l.trans (typein_lt_type _ _))
  obtain ⟨z,tz,zp,s⟩ := (Guard.start W).self ((typein_lt_typein _).mp (et.trans_lt l))
  have a := et.symm.trans_lt ((typein_lt_typein _).mpr tz)
  exact (Level.top_bound (Level.base c) s tz v a p).trans_lt ((typein_lt_typein _).mpr zp)

theorem top_gamma (c : FitsRoot C) (v : 0 < V.length)
    (l : R V < Fair.gamma 2 1) (p : Path D (top C V)) : R (top C V) < Fair.gamma 2 1 := by
  let o := IsWellOrder.linearOrder (Fair.Lt 2 1)
  let d : @Fair.Naming 2 1 ℕ o := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
  exact @top_bound V C ℕ o ⟨Fair.wellFounded _ _⟩ inferInstance d.witness c v l p

#print axioms Guard.cost
#print axioms Level.control
#print axioms Level.top_bound
#print axioms top_bound
#print axioms top_gamma
end
end OmegaExit
