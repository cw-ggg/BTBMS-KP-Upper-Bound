import R5TbmsInterval

/-! Ordinal depth. A supremum may have children of unbounded finite depth.
    More generally every strictly smaller depth is available to it. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO
open scoped Ordinal
noncomputable section
variable {a b d e : Ordinal.{0}} {V : Diagram}

def price (d : Ordinal.{0}) := R four + 1 + 1 + d

def Grade (d a : Ordinal.{0}) : Prop :=
  ∀ {X : Type} [LinearOrder X] (W : Static (Tower.rel 1) ((· < ·) : X → X → Prop))
    {j : ℕ} {x y : X}, price d < typein (Tower.rel 1) j → W.edge j x y → LocalRoom W x a

theorem price_mono : StrictMono price := fun _ _ h => add_lt_add_right h _

theorem seed_cost (d : Ordinal.{0}) : R four + 1 + 1 ≤ price d := le_self_add

theorem Grade.seed : Grade 0 (R four) := by
  intro X o W i x y hi e
  obtain ⟨_,_,_,_,_,n,s,_,hn⟩ := exact_levels W (space (n:=1) le_rfl)
  have p := W.weaken e ((typein_lt_typein _).mp ((hn.trans_le (seed_cost _)).trans_lt hi))
  intro C g
  obtain ⟨a,b,ga,gb,ab,bx⟩ := Higher.pair p s.step g
  exact ⟨{a,b},by simp [All,ga,gb],by simp [Below,W.valid bx,W.valid (W.trans ab bx)],height ab s.start⟩

theorem Grade.grow (h : Grade d a) (g : Grove.Built a V) : Grade d (R V) := by
  intro X o W i x y hi e
  obtain ⟨_,_,_,_,_,n,s,f,hn⟩ := exact_levels W (space (n:=1) le_rfl)
  have l := (typein_lt_typein _).mp ((hn.trans_le (seed_cost _)).trans_lt hi)
  exact local_built (W.weaken e l) s f (h W hi e) g

theorem Grade.limit {r f : ℕ → Ordinal.{0}} (small : ∀ i, r i < d) (h : ∀ i, Grade (r i) (f i)) :
    Grade d (⨆ i, f i) := by
  intro X o W i x y hi e
  obtain ⟨j,hj⟩ := typein_surj _ (hi.trans (typein_lt_type _ _))
  exact local_sup e ((typein_lt_typein _).mp (hj.trans_lt hi)) f
    fun a k => h k W ((price_mono (small k)).trans_eq hj.symm) a

theorem Grade.crown (h : Grade d a) (c : Grove.Crowned a V) : Grade (d+1) (R V) := by
  cases c with
  | close r e v g p =>
    rw [expand_lim (sound030.ofPath p) (by rw [Grove.crownAt,lead,lastLine];exact Nat.zero_lt_succ _)]
    apply Grade.limit (r:=fun _ => d) (fun _ => Order.lt_succ d)
    intro i
    rw [Grove.crown_op p]
    exact h.grow (Grove.joint_built p r e v g (i+1))

theorem Grade.static {Z : Type} {R' : Z → Z → Prop} [w : IsWellOrder Z R']
    (T : Static (Tower.rel 1) R') (h : Grade d a) (hd : d < R four) : a < typein R' T.p := by
  letI o := IsWellOrder.linearOrder R'
  letI wf : WellFoundedLT Z := ⟨w.wf⟩
  have one := one_lt_omega0.trans four_facts.1
  have p := four_facts.2.1
  have l : price d + 1 < Tower.rank 1 := by
    unfold price
    rw [add_assoc (R four) 1,add_assoc (R four),add_assoc (R four)]
    exact (add_lt_add_right (p (p (p one one) hd) one) _).trans double
  obtain ⟨i,hi⟩ := typein_surj (Tower.rel 1) l
  have b := h T ((Order.lt_succ _).trans_eq hi.symm) (T.initial _)
  obtain ⟨_,_,_,_,_,_,s,_⟩ := Grove.levels T (space (n:=1) le_rfl)
  have c : More.RoomAt T (a+1) := b.add (.one (T.initial _) s.step)
  exact Order.succ_le_iff.mp c.bound

theorem Grade.bound (h : Grade d a) (hd : d < R four) : a < endpoint 1 := by
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel 1)) := Tower.wo 2
  exact h.static (Fair.witness (Tower.rel 1)) hd

#print axioms Grade.seed
#print axioms Grade.limit
#print axioms Grade.crown
#print axioms Grade.bound
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
