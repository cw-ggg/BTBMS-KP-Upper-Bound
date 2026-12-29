import R5NewPositionBudget

/-! 把附图接在新七行的第一点，保留整块的旧首点。 -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested
open Forest (attach)
open scoped Ordinal
noncomputable section
variable {G : Next.Root} {V Y : Diagram}

def extend (Y : Diagram) (G : Next.Root) : Next.Root where
  body u := G.body u ++ attach (u+(G.body u).length) (sector (u+1) (u+(G.body u).length)) Y
  nz := by simp [G.nz]
  move := by
    intro u n f l
    have sz : (G.body (u+n)).length = (G.body u).length := by rw [←G.move l,List.length_map]
    have a : Lift f (u+(G.body u).length) n := ⟨l.zero,l.one,l.mono,fun _ h => l.high _ (by omega)⟩
    rw [List.map_append,G.move l,a.attach,sector_move l.zero l.one a.high,
      l.next,sz,show u+(G.body u).length+n=u+n+(G.body u).length by omega]

theorem split (Y : Diagram) (G : Next.Root) (V : Diagram) : front (extend Y G) V =
    front G V ++ attach (front G V).length (sector (V.length+1) (front G V).length) Y := by
  rw [front,extend,front,List.length_append,List.append_assoc]

theorem series_eq (Y : Diagram) (G : Next.Root) (V : Diagram) (i : ℕ) :
    series (front G V) (attach (front G V).length (sector (V.length+1) (front G V).length) Y) i =
    front ((extend Y)^[i] G) V := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have len := series_len (front G V) (attach (front G V).length (sector (V.length+1) (front G V).length) Y) i
    rw [ih] at len
    rw [series,ih,Function.iterate_succ_apply',split,len,tile,Forest.attach_slide le_rfl]
    have hi : V.length+1 ≤ (front G V).length := by
      have := List.length_pos_iff.mpr (G.nz V.length)
      rw [front,List.length_append];omega
    let m := (attach (front G V).length (sector (V.length+1) (front G V).length) Y).length
    let f := slide ((front G V).length+1) m i
    have l : ∀ t, (front G V).length < t → f t = t + i*m := fun _ h => if_neg (by omega)
    have sh := sector_move (f:=f) (h:=V.length+1) (by exact if_pos (by omega)) (by exact if_pos (by omega)) l
    rw [show f (V.length+1) = V.length+1 from if_pos (by omega)] at sh
    rw [sh]

theorem descendants (p : Path IBLP.D (front (extend Y G) V)) (y : Path IBLP.D Y) (ne : Y ≠ []) (i : ℕ) :
    0 < (active (front (extend Y G) V)).pivot ∧
    ∃ r : ℕ, op (front (extend Y G) V) (i+2) = front ((extend (op Y (i+2)))^[r+1] G) V := by
  rw [split] at p ⊢
  obtain ⟨a,r,e⟩ := Forest.tail_step (by simp [sector]) y ne p i
  exact ⟨a,r,e.trans (series_eq ..)⟩

variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} [IsWellOrder ℕ L] {a b : Ordinal.{0}}

theorem repeat_budget (g : Budget W G a)
    (f : ∀ {G d}, Budget W G d → Budget W (extend Y G) (d+b)) (r : ℕ) :
    Budget W ((extend Y)^[r] G) (a + b * (r : Ordinal.{0})) := by
  induction r with
  | zero => simpa using g
  | succ r ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ,←Order.succ_eq_add_one,Ordinal.mul_succ,←add_assoc]
    exact f ih

def fee (Y : Diagram) := R four * ω ^ R Y

theorem fee_lt {Z : Diagram} (l : R Z < R Y) (r : ℕ) : fee Z * (r : Ordinal.{0}) + 1 < fee Y := by
  have f := one_lt_omega0.trans R5Tbms.four_facts.1
  have o : 1 ≤ ω ^ R Z := Order.one_le_iff_ne_zero.mpr (opow_pos _ omega0_pos).ne'
  have u : 1 ≤ fee Z := f.le.trans (by unfold fee; simpa using mul_le_mul_of_nonneg_left o (show (0 : Ordinal.{0}) ≤ R four from bot_le))
  calc
    _ ≤ fee Z * (r : Ordinal.{0}) + fee Z := add_le_add_right u _
    _ = fee Z * (↑(r+1) : Ordinal.{0}) := by rw [Nat.cast_succ,←Order.succ_eq_add_one,Ordinal.mul_succ]
    _ < fee Y := by
      rw [fee,fee,mul_assoc]
      exact mul_lt_mul_of_pos_left (opow_mul_lt_opow (natCast_lt_omega0 _) l) (bot_lt_of_lt f)

theorem paid (y : Path IBLP.D Y) (g : Budget W G a) : Budget W (extend Y G) (a + fee Y) := by
  induction h : R Y using WellFoundedLT.induction generalizing Y G a with
  | ind u ih =>
    by_cases ne : Y = []
    · subst Y
      rw [fee,rank_empty,opow_zero,mul_one]
      exact g.grow
    refine ⟨g.1.trans le_self_add,?_⟩
    intro j n price jn
    refine ⟨(g.2 (le_self_add.trans price) jn).1,?_⟩
    intro x z v S V l st low e _ b p
    change Path IBLP.D (front (extend Y G) V) at p
    change Strong _ _ (R (front (extend Y G) V))
    rw [expand_lim (sound030.ofPath p) (descendants p y ne 0).1]
    refine (Further.pool_limit st low b e _ ?_).mono (Finset.insert_subset_insert _
      (Finset.insert_subset (by simp) Finset.subset_union_left))
    intro w x C wx seed i
    obtain ⟨r,eq⟩ := (descendants p y ne i).2
    have p' := p.next (i+2) ((sound030.ofPath p).always _)
    rw [eq] at p' ⊢
    have lt := step_lt (sound030.ofPath y) (Y:=op Y (i+2)) ⟨ne,_,rfl⟩
    have recStep := repeat_budget (Y:=op Y (i+2)) (b:=fee (op Y (i+2))) g
      (fun a => ih _ (lt.trans_eq h) (y.next _ ((sound030.ofPath y).always _)) a rfl) (r+1)
    exact recStep.pool (by rw [add_assoc];exact (add_lt_add_right (fee_lt lt _) _).trans_le price) jn wx seed l p'

#print axioms paid
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
