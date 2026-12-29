import R5TbmsSocket

/-! A uniform cost for arbitrary reachable decorations. The socket can itself
    be a decorated movable root, without a fixed bound on the nesting depth. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested
open Forest (attach tail_step)
open scoped Ordinal
noncomputable section
variable {a b d : Ordinal.{0}} {G H : Next.Root} {V Y : Diagram}

def Cost (G : Next.Root) (a : Ordinal.{0}) : Prop :=
  ∀ {V : Diagram}, 0 < V.length → Path IBLP.D (V ++ G.body V.length) →
    ∀ {d}, Grade d (R V) → Grade (d+a) (R (V ++ G.body V.length))

theorem Reusable.cost (r : Reusable G) : Cost G 1 := fun l p _ h => h.crown (r _ l p)

def decorate (G : Next.Root) (Y : Diagram) : Next.Root where
  body u := attach u (G.body u) Y
  nz := by intro u; simp [attach,G.nz]
  move := by
    intro u n f l
    rw [l.attach,G.move l]

theorem tile_eq (G : Next.Root) (l : 0 < V.length) (i : ℕ) :
    tile V (G.body V.length) i = G.body (series V (G.body V.length) i).length := by
  rw [tile,series_len]
  apply G.move
  exact ⟨if_pos (by omega),if_pos (by omega),by intro x y h;unfold slide;split_ifs <;> omega,
    fun _ h => if_neg (by omega)⟩

theorem Cost.series (h : Cost G a) (l : 0 < V.length) (g : Grade d (R V)) (i : ℕ)
    (p : Path IBLP.D (TR.series V (G.body V.length) i)) :
    Grade (d + a * (i : Ordinal.{0})) (R (TR.series V (G.body V.length) i)) := by
  induction i with
  | zero => rw [Nat.cast_zero,mul_zero,add_zero];exact g
  | succ i ih =>
    rw [TR.series,tile_eq G l] at p ⊢
    rw [Nat.cast_succ,←Order.succ_eq_add_one,Ordinal.mul_succ,←add_assoc]
    exact h (by rw [series_len];exact Nat.add_pos_left l _) p (ih (p.trans (Path.append ..)))

theorem Cost.decorate (h : Cost G a) (pos : 0 < a) (py : Path IBLP.D Y) :
    Cost (R5Tbms.decorate G Y) (a * ω ^ R Y) := by
  intro V
  induction hy : R Y using WellFoundedLT.induction generalizing V Y with
  | ind b ih =>
    by_cases ne : Y = []
    · subst Y
      rw [←hy,rank_empty,opow_zero,mul_one]
      intro l p d g
      simp only [R5Tbms.decorate,attach,List.map_nil,List.append_nil] at p ⊢
      exact h l p g
    intro l p d g
    let U := G.body V.length
    change Path IBLP.D (V ++ attach V.length U Y) at p
    change Grade _ (R (V ++ attach V.length U Y))
    have step := tail_step (G.nz _) py ne p
    choose r eq using fun i => (step i).2
    have smaller (i) : R (op Y (i+2)) < b :=
      (step_lt (sound030.ofPath py) ⟨ne,_,rfl⟩).trans_eq hy
    let cost (i : ℕ) := d + a * ω ^ R (op Y (i+2)) * ((r i + 1 : ℕ) : Ordinal.{0})
    have low (i : ℕ) : cost i < d + a * ω ^ b := by
      unfold cost
      rw [mul_assoc]
      exact add_lt_add_right (mul_lt_mul_of_pos_left
        (opow_mul_lt_opow (natCast_lt_omega0 _) (smaller i)) pos) _
    rw [expand_lim (sound030.ofPath p) (step 0).1]
    apply Grade.limit low
    intro i
    have c : Cost (R5Tbms.decorate G (op Y (i+2))) (a * ω ^ R (op Y (i+2))) := fun {_} =>
      ih _ (smaller i) (py.next _ ((sound030.ofPath py).always _)) rfl
    have q := p.next (i+2) ((sound030.ofPath p).always _)
    rw [eq i] at q ⊢
    exact @Cost.series _ d (R5Tbms.decorate G (op Y (i+2))) V c l g (r i+1) q

def unit : Diagram := [TR.link 0 1]

theorem unit_path : Path IBLP.D unit := Further.four_path.trans (Path.ofPrefix ⟨four.drop 1,rfl⟩)

theorem unit_rank : R unit = 1 := by
  rw [succ_eq (sound030.ofPath unit_path) (by decide) rfl,show unit.dropLast=[] from rfl,
    rank_empty,Order.succ_eq_add_one,zero_add]

theorem close_eq (G : Next.Root) (V : Diagram) : V ++ (decorate G unit).body V.length = latch V (G.body V.length) := by
  rw [latch,List.length_append,List.append_assoc];rfl

theorem Cost.close (h : Cost G a) (pos : 0 < a) : Cost (R5Tbms.decorate G unit) (a * ω) := by
  have c : Cost (R5Tbms.decorate G unit) (a * ω ^ R unit) := h.decorate pos unit_path
  rw [unit_rank,opow_one] at c
  exact @c

def append (G H : Next.Root) : Next.Root where
  body u := G.body u ++ H.body (u+(G.body u).length)
  nz := by intro u; simp [G.nz]
  move := by
    intro u n f l
    have l' : Lift f (u+(G.body u).length) n := ⟨l.zero,l.one,l.mono,fun i h => l.high _ (by omega)⟩
    have len : (G.body (u+n)).length = (G.body u).length := by rw [←G.move l,List.length_map]
    rw [List.map_append,G.move l,H.move l',len,show u+(G.body u).length+n = u+n+(G.body u).length by omega]

theorem Cost.append (g : Cost G a) (h : Cost H b) : Cost (R5Tbms.append G H) (a+b) := by
  intro V l p d s
  simp only [R5Tbms.append,←List.length_append,←List.append_assoc] at p ⊢
  rw [←add_assoc]
  exact h (by rw [List.length_append];omega) p (g l (p.trans (Path.append ..)) s)

/-- Decoration takes a reachable argument below the four-row rank. In particular
    a single successor gives the original latch, at arbitrary finite depths. -/
inductive Composite : Next.Root → Prop
  | crown {G : Next.Root} : Reusable G → Composite G
  | append {G H : Next.Root} : Composite G → Composite H → Composite (R5Tbms.append G H)
  | decorate {G : Next.Root} {Y : Diagram} : Composite G → Path IBLP.D Y → R Y < R four →
      Composite (R5Tbms.decorate G Y)

theorem Composite.close (h : Composite G) : Composite (R5Tbms.decorate G unit) :=
  h.decorate unit_path (unit_rank.trans_lt (one_lt_omega0.trans four_facts.1))

theorem Composite.cost (h : Composite G) : ∃ a, 0 < a ∧ a < R four ∧ Cost G a := by
  induction h with
  | crown g => exact ⟨1,zero_lt_one,one_lt_omega0.trans four_facts.1,g.cost⟩
  | append _ _ ig ih =>
    obtain ⟨a,pa,la,g⟩ := ig
    obtain ⟨b,pb,lb,h⟩ := ih
    exact ⟨_,add_pos pa pb,four_facts.2.1 la lb,g.append h⟩
  | decorate _ p l ih =>
    obtain ⟨a,pa,la,g⟩ := ih
    have fixed : ω ^ R four = R four := by rw [YNext.one];exact OneY.PairPTO.seed_fixed (s:=1) (by decide)
    have low := ((opow_lt_opow_iff_right one_lt_omega0).mpr l).trans_eq fixed
    exact ⟨_,mul_pos pa (opow_pos _ omega0_pos),four_facts.2.2 la low,g.decorate pa p⟩

theorem Composite.bound (h : Composite G) (l : 0 < V.length) (p : Path IBLP.D (V ++ G.body V.length))
    (g : Grade d (R V)) (hd : d < R four) : R (V ++ G.body V.length) < endpoint 1 := by
  obtain ⟨_,_,ha,c⟩ := h.cost
  exact Grade.bound (c l p g) (four_facts.2.1 hd ha)

theorem Composite.four_bound (h : Composite G) (p : Path IBLP.D (four ++ G.body four.length)) :
    R (four ++ G.body four.length) < endpoint 1 :=
  h.bound (by decide) p Grade.seed (omega0_pos.trans four_facts.1)

theorem cap_strict : R cap < endpoint 1 := by
  have eq : four ++ (decorate crownRoot unit).body four.length = cap := close_eq crownRoot four
  rw [←eq]
  exact (Composite.crown reusable_packet).close.four_bound (eq.symm ▸ cap_path)

#print axioms Cost.decorate
#print axioms Cost.append
#print axioms Composite.bound
#print axioms cap_strict
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
