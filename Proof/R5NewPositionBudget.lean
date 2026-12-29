import R5NewPositionRise

/-! 用标签序的连续区间安放任意多次带回指的七行块。 -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested
open Further (Pool after_guard)
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {w x : X} {k q j n : ℕ} {C : Env X}
  {ρ : ℕ → ℕ} {δ : More.Bands} [IsWellOrder ℕ L]
  {a b : Ordinal.{0}} {G : Next.Root} {V : Diagram}

def Budget (W : Static L ((· < ·) : X → X → Prop)) (G : Next.Root) (a : Ordinal.{0}) :=
  R four ≤ a ∧ ∀ {k q}, a ≤ typein L k → L k q → Pays W k epsilon ∧ Next.Fund G W k q

omit [IsWellOrder ℕ L] in
theorem raise_pay (p : Pays W k epsilon) (l : L k j) : Pays W j epsilon := by
  intro x S a s d
  exact p s (fun t h => W.weaken (d t h) l)

theorem initial (W : Static L ((· < ·) : X → X → Prop)) (space : R four + 1 + 1 < type L) :
    Budget W Further.root (R four+1+1) := by
  obtain ⟨k,q,ρ,δ,j,n,s,f,hn⟩ := R5Tbms.exact_levels W (by rw [←add_assoc,R5Tbms.add_four];exact space)
  refine ⟨le_self_add.trans le_self_add,?_⟩
  intro l m h lm
  have qj : L q j := _root_.trans s.scale.top s.hi
  have ql : L q l := (typein_lt_typein L).mp (((typein_lt_typein L).mpr (_root_.trans qj s.step)).trans_le (hn.trans_le h))
  have kl := _root_.trans s.lo ql
  have qm := _root_.trans ql lm
  refine ⟨raise_pay s.pay kl,?_⟩
  intro x z v S V u st d e r b p
  exact f u st (fun t ht => W.weaken (d t ht) kl) (W.weaken e qm) (W.weaken r qm) b p

theorem Budget.more (g : Budget W G a) (ab : a ≤ b) : Budget W G b :=
  ⟨g.1.trans ab,fun h l => g.2 (ab.trans h) l⟩

theorem Budget.grow (g : Budget W G a) : Budget W (grow G) (a + R four) := by
  refine ⟨le_add_self,?_⟩
  intro j n h jn
  have w := R5Tbms.four_facts.1
  have p := R5Tbms.four_facts.2.1
  have o := one_lt_omega0.trans w
  have zj : a+1+ω+1 < typein L j := by
    rw [add_assoc a,add_assoc a];exact (add_lt_add_right (p (p o w) o) _).trans_le h
  have yj := (Order.lt_succ _).trans zj
  have qj : a+1 < typein L j := (lt_add_of_pos_right _ omega0_pos).trans yj
  obtain ⟨k,hk⟩ := typein_surj L (((Order.lt_succ a).trans qj).trans (typein_lt_type _ _))
  obtain ⟨q,hq⟩ := typein_surj L (qj.trans (typein_lt_type _ _))
  obtain ⟨y,hy⟩ := typein_surj L (yj.trans (typein_lt_type _ _))
  obtain ⟨z,hz⟩ := typein_surj L (zj.trans (typein_lt_type _ _))
  have kq := (typein_lt_typein L).mp (hk.trans_lt ((Order.lt_succ _).trans_eq hq.symm))
  obtain ⟨pay,f⟩ := g.2 hk.ge kq
  have low (i : ℕ) : a+1+(i : Ordinal.{0}) < typein L y := (add_lt_add_right (natCast_lt_omega0 _) _).trans_eq hy.symm
  choose σ eq using fun i => typein_surj L ((low i).trans (typein_lt_type _ _))
  have inc : Scale L q σ := by
    constructor
    · apply (typein L).injective
      rw [eq,Nat.cast_zero,add_zero,hq]
    intro u v l
    apply (typein_lt_typein L).mp
    rw [eq,eq];exact add_lt_add_right (Nat.cast_lt.mpr l) _
  have qy := (typein_lt_typein L).mp (hq.trans_lt ((lt_add_of_pos_right _ omega0_pos).trans_eq hy.symm))
  have yz := (typein_lt_typein L).mp (hy.trans_lt ((Order.lt_succ _).trans_eq hz.symm))
  have zj' := (typein_lt_typein L).mp (hz.trans_lt zj)
  have setup : More.Setup W k q σ ⟨y,z⟩ j n := ⟨pay,kq,⟨inc,fun i =>
    (typein_lt_typein _).mp ((eq i).trans_lt (low i)),yz,_root_.trans qy yz⟩,zj',jn,le_add_self.trans h⟩
  exact ⟨raise_pay pay (_root_.trans kq (_root_.trans qy (_root_.trans yz zj'))),fund_grow setup f⟩

theorem Budget.pool (g : Budget W G a) (h : a+1 < typein L j) (jn : L j n)
    (e : W.edge n w x) (b : Pool W C j w (R V)) (v : 0 < V.length)
    (p : Path IBLP.D (V ++ G.body V.length)) : Pool W C j w (R (V ++ G.body V.length)) := by
  obtain ⟨k,hk⟩ := typein_surj L (((Order.lt_succ a).trans h).trans (typein_lt_type _ _))
  obtain ⟨q,hq⟩ := typein_surj L (h.trans (typein_lt_type _ _))
  have kq := (typein_lt_typein L).mp (hk.trans_lt ((Order.lt_succ _).trans_eq hq.symm))
  have qj := (typein_lt_typein L).mp (hq.trans_lt h)
  intro D d
  obtain ⟨y,gy,yw⟩ := send e jn d.1
  obtain ⟨S,gs,bs,ss⟩ := b _ (after_guard d yw)
  obtain ⟨z,r,gz,gr,zr,rw⟩ := Higher.pair e jn (C:=(D.guard j y).more S)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨d.1,yw⟩,bs⟩)
  obtain ⟨l,sz⟩ := Fits.more.mp gz
  obtain ⟨gz',yz⟩ := Fits.guard.mp l
  have gr' := (Fits.guard.mp (Fits.more.mp gr).1).1
  have st := (g.2 hk.ge kq).2 v (ss.mono (Finset.subset_insert ..))
    (fun _ ht => W.weaken (Fits.guard.mp (gs _ ht)).2 (_root_.trans kq qj))
    (W.weaken yz qj) (W.weaken zr qj) sz p
  exact ⟨_,(Finset.forall_mem_insert ..).mpr ⟨gy,Finset.forall_mem_union.mpr
    ⟨fun _ ht => (Fits.guard.mp (gs _ ht)).1,by simp [gz',gr']⟩⟩,
    (Finset.forall_mem_insert ..).mpr ⟨W.valid yw,Finset.forall_mem_union.mpr
    ⟨bs,by simp [W.valid (W.trans zr rw),W.valid rw]⟩⟩,st⟩

#print axioms Budget.pool
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
