import OrdinalBridge.OmegaExit.Levels

/-! 以二周期行为根，再把任意真实装饰放在这一行上。固定第一坐标的共同界
容纳每一片物理展开中的全部副本，不再预设副本数。 -/
set_option autoImplicit false
namespace OmegaExit
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR OmegaY.PTO OmegaY.Keys Ordinal OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi
open Next (Root)
open Forest (attach tail_step join_eq)
open scoped Ordinal
noncomputable section
variable {V Y : Diagram} {C : Root} {α : Ordinal.{0}}
variable {X : Type} [LinearOrder X] [WellFoundedLT X] [Countable X] {W : Bands 2 2 X} {x y t u : X} {q : Key 2 X}
local notation "rk" => typein ((· < ·) : X → X → Prop)

def row (h k : ℕ) : Diagram := [⟨2,[0,1,h,k+1],[]⟩]

def add (C : Root) (Y : Diagram) : Root where
  body u := C.body u ++ attach (u+(C.body u).length) (row (u+1) (u+(C.body u).length)) Y
  nz := by intro u;simp [C.nz]
  move := by
    intro u n f l
    have e := congrArg List.length (C.move l)
    rw [List.length_map] at e
    have d : Nested.Lift f (u+(C.body u).length) n := { l with high := fun i h => l.high i (by omega) }
    have h : u+(C.body u).length+n = u+n+(C.body (u+n)).length := by omega
    rw [List.map_append,d.attach,C.move l]
    simp only [row,List.map_cons,List.map_nil,pushLine,l.zero,l.one,l.next,d.next,h]

theorem grow_add (C : Root) (V Y : Diagram) :
    V ++ (add C Y).body V.length = (V ++ C.body V.length) ++ attach (V ++ C.body V.length).length
      (row (V.length+1) (V ++ C.body V.length).length) Y := by
  simp only [add,List.length_append,List.append_assoc]

def copies (C : Root) (Y : Diagram) : ℕ → Root
  | 0 => C
  | n+1 => add (copies C Y n) Y

theorem layout (C : Root) (V Y : Diagram) (n : ℕ) (v : 0 < V.length) :
    V ++ (copies C Y n).body V.length = series (V ++ C.body V.length)
      (attach (V ++ C.body V.length).length (row (V.length+1) (V ++ C.body V.length).length) Y) n := by
  let T := V ++ C.body V.length
  let A := attach T.length (row (V.length+1) T.length) Y
  have tl : V.length < T.length := by
    have := List.length_pos_iff.mpr (C.nz V.length)
    unfold T;rw [List.length_append];omega
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,grow_add,ih,series]
    apply congrArg (_ ++ ·)
    change attach (series T A n).length (row (V.length+1) (series T A n).length) Y = tile T A n
    let f := TR.slide (T.length+1) A.length n
    have l : Nested.Lift f T.length (n*A.length) := by
      constructor
      · exact if_pos (by omega)
      · exact if_pos (by omega)
      · intro i j ij;unfold f TR.slide;split_ifs <;> omega
      · intro i h;exact if_neg (by omega)
    have k : f (V.length+1) = V.length+1 := if_pos (by omega)
    rw [series_len,tile]
    change _ = A.map (pushLine f)
    rw [show A.map (pushLine f) = _ from l.attach (B:=row (V.length+1) T.length) (Y:=Y)]
    simp only [row,List.map_cons,List.map_nil,pushLine,l.zero,l.one,k,l.next]

omit [Countable X] in
theorem Level.iterate (c : Level C W t) (f : ∀ {C : Root} {t u : X}, Level C W t → rk t + α ≤ rk u → Level (add C Y) W u)
    (n : ℕ) (l : rk t + α * (n : Ordinal) ≤ rk u) : Level (copies C Y n) W u := by
  induction n generalizing u with
  | zero =>
    rw [Nat.cast_zero,mul_zero,add_zero] at l
    have d : t ≤ u := not_lt.mp (fun h => l.not_gt ((typein_lt_typein _).mpr h))
    intro x y q s h e;exact c s (d.trans_lt h) ((WithTop.coe_le_coe.mpr d).trans e)
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,←add_assoc] at l
    obtain ⟨z,h⟩ := typein_surj _ (((le_self_add.trans l)).trans_lt (typein_lt_type _ _))
    exact f (ih h.ge) (by rw [h];exact l)

def cost (Y : Diagram) := ω ^ R Y + 1

theorem cost_small (l : R V < R Y) (n : ℕ) : cost V * (n : Ordinal) < ω ^ R Y := by
  have h := isPrincipal_add_omega0_opow (R Y)
  have m : cost V < ω ^ R Y := h ((isNormal_opow one_lt_omega0).strictMono l)
    (one_lt_opow.mpr ⟨one_lt_omega0,((show 0 ≤ R V from bot_le).trans_lt l).ne'⟩)
  induction n with
  | zero => rw [Nat.cast_zero,mul_zero];exact opow_pos _ omega0_pos
  | succ n ih => rw [Nat.cast_succ,mul_add,mul_one];exact h ih m

theorem Level.add (py : Path D Y) (c : Level C W t) (l : rk t + cost Y ≤ rk u) :
    Level (OmegaExit.add C Y) W u := by
  induction e : R Y using WellFoundedLT.induction generalizing C Y t u with
  | ind β ih =>
    rw [cost,←add_assoc] at l
    have d : rk t + ω ^ R Y < rk u := (Order.lt_succ _).trans_le l
    intro x y q s ux lo V v a p
    by_cases ny : Y = []
    · subst Y
      have h : Level (OmegaExit.next C) W u := c.next ((typein_lt_typein _).mp (le_self_add.trans_lt d))
      have eq : OmegaExit.add C [] = OmegaExit.next C := by simp only [OmegaExit.add,Forest.attach,row,List.map_nil,List.append_nil,OmegaExit.next]
      rw [eq] at p ⊢
      exact h s ux lo v a p
    obtain ⟨m,em⟩ := typein_surj _ (d.trans (typein_lt_type _ _))
    have mu := (typein_lt_typein _).mp (em.trans_lt d)
    have k : axis 1 m < q := ⟨0,fun i h => (Fin.not_lt_zero i h).elim,(WithTop.coe_lt_coe.mpr mu).trans_le lo⟩
    obtain ⟨z,b,mz,zx,g⟩ := s.price a (mu.trans ux) k
    rw [grow_add] at p ⊢
    have steps := tail_step (by simp [row]) py ny p
    rw [expand_lim (sound030.ofPath p) (steps 0).1]
    refine lt_of_le_of_lt (Ordinal.iSup_le_iff.mpr ?_) ((typein_lt_typein _).mpr zx)
    intro n
    obtain ⟨r,w⟩ := (steps n).2
    have pn := p.next (n+2) ((sound030.ofPath p).always _)
    rw [w,←layout C V _ _ v] at pn ⊢
    have sy := sound030.ofPath py
    have down : R (op Y (n+2)) < R Y := step_lt sy ⟨ny,n+2,rfl⟩
    have small := ((add_lt_add_right (cost_small down (r+1)) (rk t)).trans_eq em.symm).le
    have a' : Level (copies C (op Y (n+2)) (r+1)) W m :=
      c.iterate (fun c' l' => ih _ (down.trans_eq e) (py.next _ (sy.always _)) c' l' rfl) _ small
    exact (a' g mz le_rfl v b pn).le

#print axioms grow_add
#print axioms layout
#print axioms Level.iterate
#print axioms cost_small
#print axioms Level.add
end
end OmegaExit
