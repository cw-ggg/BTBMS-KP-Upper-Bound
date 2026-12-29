import OrdinalBridge.OmegaExit.Margin2

/-! 两带的第二带以实际装饰的秩为键首。共同反射一次，覆盖所有孩子的所有物理副本。 -/
set_option autoImplicit false
namespace OmegaExit
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR OmegaY.PTO OmegaY.Keys Ordinal OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi
open Next (Root)
open Forest (attach tail_step join_eq)
noncomputable section
variable {V Y : Diagram} {C : Root} {α : Ordinal.{0}}

def append (C : Root) (V Y : Diagram) := V ++ attach V.length (C.body V.length) Y

def FitsRoot (C : Root) := ∀ {β : Ordinal.{0}}, LocalStatic.Closed β →
  ∀ {V : Diagram}, 0 < V.length → R V < β → Path D (V ++ C.body V.length) → R (V ++ C.body V.length) < β

theorem series_bound (hv : 0 < V.length) (l : R V < α)
    (pay : ∀ {T : Diagram}, 0 < T.length → R T < α → Path D (append C T Y) → R (append C T Y) < α)
    (n : ℕ) (p : Path D (series V (attach V.length (C.body V.length) Y) n)) :
    R (series V (attach V.length (C.body V.length) Y) n) < α := by
  let A := attach V.length (C.body V.length) Y
  induction n with
  | zero => exact l
  | succ n ih =>
    have h := ih (p.trans (Path.append _ _))
    have f : Nested.Lift (TR.slide (V.length+1) A.length n) V.length (n*A.length) := by
      constructor
      · exact if_pos (by omega)
      · exact if_pos (by omega)
      · intro i j e;unfold TR.slide;split_ifs <;> omega
      · intro i e;exact if_neg (by omega)
    have e : tile V A n = attach (series V A n).length (C.body (series V A n).length) Y := by
      rw [tile,series_len]
      exact f.attach.trans (congrArg (fun a => attach _ a Y) (C.move f))
    change Path D (series V A n ++ tile V A n) at p
    change R (series V A n ++ tile V A n) < α
    rw [e] at p ⊢
    exact pay (T:=series V A n) (by rw [series_len];omega) h p

variable {X : Type} [LinearOrder X] [WellFoundedLT X] [Countable X] {W : Bands 2 2 X} {x y t : X}
local notation "rk" => typein ((· < ·) : X → X → Prop)

theorem Guard.decorate (c : FitsRoot C) (s : Guard W x y (axis 1 t)) (tx : t ≤ x)
    (v : 0 < V.length) (a : R V < rk x) (py : Path D Y) (l : R Y < rk t)
    (p : Path D (append C V Y)) : R (append C V Y) < rk x := by
  induction t using WellFoundedLT.induction generalizing x y V Y with
  | ind t ih =>
    by_cases ny : Y = []
    · subst Y
      simp only [append,attach,List.map_nil,List.append_nil] at p ⊢
      exact c s.closed v a p
    obtain ⟨u,e⟩ := typein_surj _ (l.trans (typein_lt_type _ _))
    have ut := (typein_lt_typein _).mp (e.trans_lt l)
    obtain ⟨z,b,uz,zx,g⟩ := s.price a (ut.trans_le tx) (headKey_lt ut _ _)
    have steps := tail_step (C.nz _) py ny p
    rw [expand_lim (sound030.ofPath p) (steps 0).1]
    refine lt_of_le_of_lt (Ordinal.iSup_le_iff.mpr ?_) ((typein_lt_typein _).mpr zx)
    intro n
    obtain ⟨r,w⟩ := (steps n).2
    have pn := p.next (n+2) ((sound030.ofPath p).always _)
    unfold append at pn ⊢
    rw [w] at pn ⊢
    have sy := sound030.ofPath py
    have l' : R (op Y (n+2)) < rk u := (step_lt sy ⟨ny,n+2,rfl⟩).trans_eq e.symm
    exact (series_bound v b (fun h k j => ih u ut g uz.le h k (py.next _ (sy.always _)) l' j) _ pn).le

theorem Guard.repeat (c : FitsRoot C) (s : Guard W x y (axis 1 x))
    (v : 0 < V.length) (a : R V < rk x) (r : Rows (V ++ C.body V.length))
    (n : ℕ) (p : Path D ((socket V (C.body V.length) r (C.nz _)).rep n)) :
    R ((socket V (C.body V.length) r (C.nz _)).rep n) < rk x := by
  let d := socket V (C.body V.length) r (C.nz _)
  have paths (i : ℕ) (hi : i ≤ n) : Path D (d.rep i) := by
    apply p.trans
    apply Path.ofPrefix
    clear p
    induction hi with
    | refl => exact List.prefix_refl _
    | @step n h ih =>
      apply ih.trans
      clear ih h
      induction n with
      | zero => exact List.nil_prefix
      | succ n h =>
        rw [d.rep_next (n+1),d.rep_next n,Link.join,Link.join]
        obtain ⟨l,e⟩ := h.map d.ren
        exact ⟨l,by rw [List.append_assoc];exact congrArg (d.first ++ ·) e⟩
  clear p
  induction n with
  | zero =>
    change R [] < _
    rw [rank_empty]
    exact (show 0 ≤ R V from bot_le).trans_lt a
  | succ n ih =>
    have m := paths (n+1) le_rfl
    rw [d.rep_next,show d.join (d.rep n) = append C V (d.rep n) from join_eq r _ _] at m
    change R (d.rep (n+1)) < _
    rw [d.rep_next,show d.join (d.rep n) = append C V (d.rep n) from join_eq r _ _]
    exact s.decorate c le_rfl v a (paths n (by omega)) (ih (fun i hi => paths i (by omega))) m

#print axioms series_bound
#print axioms Guard.decorate
#print axioms Guard.repeat
end
end OmegaExit
