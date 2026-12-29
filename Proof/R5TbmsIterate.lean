import R5TbmsLocal

/-! One additional label supports the supremum of any family uniformly
    realized on edges at the preceding label, including all crown children. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Marked Nested
open scoped Ordinal
noncomputable section
open More (Setup Bands)
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {x y z v w u : X} {I J S T : Finset X}
  {k q j n t : ℕ} {C : Env X} {V B Y A : Diagram} {ρ : ℕ → ℕ}
  {α β : Ordinal.{0}} {δ : Bands}

theorem finite_room {Z : Type} {R' : Z → Z → Prop} [w : IsWellOrder Z R'] [Countable Z]
    (T : Static (· < ·) R') (d : ℕ) : R four + (d : Ordinal.{0}) < typein R' T.p := by
  letI o := IsWellOrder.linearOrder R'
  letI wf : WellFoundedLT Z := ⟨w.wf⟩
  induction d with
  | zero => rw [Nat.cast_zero,add_zero];exact first_gap T
  | succ d ih =>
    obtain ⟨a,h,e⟩ := T.send (T.initial 1) (show 0 < 1 by decide) ih
    rw [Nat.cast_succ,←add_assoc]
    exact (Order.succ_le_iff.mpr h).trans_lt ((typein_lt_typein _).mpr (T.valid e))

theorem available (d : ℕ) : R four + (d : Ordinal.{0}) < Tower.rank 1 := by
  letI : IsWellOrder ℕ (Fair.Lt (· < ·)) := Tower.wo 1
  exact (finite_room (Fair.witness (· < ·)) d).trans (typein_lt_type _ _)

/-- As in GroveScale.levels, retaining the exact rank of the upper label. -/
theorem exact_levels [IsWellOrder ℕ L] (W : Static L ((· < ·) : X → X → Prop))
    (ha : ω+ω+ω+(R four+1)+1 < type L) :
    ∃ k q ρ δ j n, Setup W k q ρ δ j n ∧ Next.Fund Further.root W k q ∧ typein L n = R four + 1 + 1 := by
  obtain ⟨n,hn⟩ := typein_surj L ha
  have hi : ω+ω+ω+(R four+1) < typein L n := (Order.lt_succ _).trans_eq hn.symm
  obtain ⟨j,hj⟩ := typein_surj L (hi.trans (typein_lt_type _ _))
  have jn := (typein_lt_typein L).mp (hj.trans_lt hi)
  have second (a : ℕ) : ω+ω+(a : Ordinal.{0}) < typein L j :=
    (add_lt_add_right (natCast_lt_omega0 a) (ω+ω)).trans_le (le_self_add.trans_eq hj.symm)
  choose r hr using fun a => typein_surj L ((second a).trans (typein_lt_type _ _))
  have up {a b : ℕ} (l : a < b) : L (r a) (r b) := by
    apply (typein_lt_typein L).mp
    rw [hr,hr];exact add_lt_add_right (Nat.cast_lt.mpr l) _
  have small' (a : ℕ) : ω+(a : Ordinal.{0}) < typein L (r 0) := by
    rw [hr,Nat.cast_zero,add_zero];exact add_lt_add_right (natCast_lt_omega0 a) _
  choose σ hs using fun a => typein_surj L ((small' a).trans (typein_lt_type _ _))
  have upσ {a b : ℕ} (l : a < b) : L (σ a) (σ b) := by
    apply (typein_lt_typein L).mp
    rw [hs,hs];exact add_lt_add_right (Nat.cast_lt.mpr l) _
  have small (n : ℕ) : (n : Ordinal.{0}) < typein L (σ 0) :=
    by rw [hs,Nat.cast_zero,add_zero];exact natCast_lt_omega0 n
  choose i eq using fun n => typein_surj L ((small n).trans (typein_lt_type _ _))
  let I : Beyond.Levels L := ⟨i,fun n => (typein_lt_typein L).mp (by rw [eq,eq];simp)⟩
  let ρ (N : ℕ) := i (3+N)
  have scale : Scale L (i 3) ρ := by
    refine ⟨rfl,?_⟩
    intro a b ab
    apply (typein_lt_typein L).mp
    unfold ρ
    rw [eq,eq];exact Nat.cast_lt.mpr (by omega)
  have below (N : ℕ) : L (ρ N) (σ 0) := (typein_lt_typein L).mp ((eq _).trans_lt (small _))
  have p : Pays W (i 2) epsilon := pay_fn I 0
  have mid (a b : ℕ) : L (ρ a) (σ b) := by
    cases b with
    | zero => exact below a
    | succ b => exact _root_.trans (below a) (upσ (Nat.zero_lt_succ _))
  have inner : Further.Inner W (i 2) (i 3) ρ ⟨σ 0,σ 1⟩ (σ 2) (σ 3) :=
    ⟨p,I.lt 2,⟨scale,below,upσ (by decide),mid 0 1⟩,upσ (by decide),upσ (by decide)⟩
  let τ (a : ℕ) := σ (3+a)
  have outer : Scale L (σ 3) τ := ⟨rfl,fun h => upσ (by omega)⟩
  have ub (a : ℕ) : L (τ a) (r 0) := (typein_lt_typein L).mp ((hs _).trans_lt (small' _))
  have pay : Pays W (σ 2) epsilon := by
    intro x S a s e
    exact p s (fun _ ht => W.weaken (e _ ht) (_root_.trans (I.lt 2) (mid 0 2)))
  exact ⟨σ 2,σ 3,τ,⟨r 0,r 1⟩,j,n,⟨pay,inner.step,⟨outer,ub,up (by decide),
    _root_.trans (ub 0) (up (by decide))⟩,(typein_lt_typein L).mp ((hr _).trans_lt (second _)),jn,
    (Order.lt_succ _).le.trans (le_add_self.trans_eq hj.symm)⟩,Further.slab_fund inner,by rw [hn,←add_assoc,add_four]⟩

/-- A finite support for a whole supremum needs only the two points of one
    edge. Each copied edge can realize the chosen summand in its own guards. -/
theorem local_sup (e : W.edge n w u) (l : L j n) (a : ℕ → Ordinal.{0})
    (h : ∀ {x y}, W.edge j x y → ∀ i, LocalRoom W x (a i)) : LocalRoom W w (⨆ i, a i) := by
  intro C g
  obtain ⟨x,y,gx,gy,xy,yw⟩ := Higher.pair e l g
  refine ⟨{x,y},by simp [All,gx,gy],by simp [Below,W.valid yw,W.valid (W.trans xy yw)],?_⟩
  rw [Strong]
  refine ⟨{j},fun f c D d b hb => ?_⟩
  have mx : x ∈ ({x,y} : Finset X) := by simp
  have my : y ∈ ({x,y} : Finset X) := by simp
  have fx := Finset.mem_image_of_mem f mx
  obtain ⟨i,hi⟩ := Ordinal.lt_iSup_iff.mp hb
  exact ⟨f x,⟨_,fx,le_rfl⟩,d _ fx, (h (c.keep j (by simp) x mx y my xy) i).down hi.le D (d _ fx)⟩

inductive Depth : ℕ → Ordinal.{0} → Prop
  | seed : Depth 0 (R four)
  | lower {d α β} : Depth d α → β ≤ α → Depth d β
  | grow {d α Y} : Depth d α → Grove.Built α Y → Depth d (R Y)
  | lim {d} {a : ℕ → Ordinal.{0}} : (∀ i, Depth d (a i)) → Depth (d+1) (⨆ i, a i)

variable {d : ℕ}

theorem Depth.crown (h : Depth d α) (c : Grove.Crowned α Y) : Depth (d+1) (R Y) := by
  cases c with
  | close r e v g p =>
    rw [expand_lim (sound030.ofPath p) (by rw [Grove.crownAt,lead,lastLine];exact Nat.zero_lt_succ _)]
    apply Depth.lim
    intro i
    rw [Grove.crown_op p]
    exact h.grow (Grove.joint_built p r e v g (i+1))
theorem Depth.room [IsWellOrder ℕ L] (s : Setup W k q ρ δ j n) (f : Next.Fund Further.root W k q)
    {r : ℕ → ℕ} (hr : StrictMono (fun i => typein L (r i))) (h0 : n = r 0) (h : Depth d α)
    (e : W.edge (r d) x y) : LocalRoom W x α := by
  induction h generalizing x y with
  | seed =>
    rw [←h0] at e
    intro C g
    obtain ⟨a,b,ga,gb,ab,bx⟩ := Higher.pair e s.step g
    exact ⟨{a,b},by simp [All,ga,gb],by simp [Below,W.valid bx,W.valid (W.trans ab bx)],height ab s.start⟩
  | lower _ l ih => exact (ih e).down l
  | @grow d α Y _ b ih =>
    have edge : W.edge n x y := by
      rw [h0]
      rcases (Nat.zero_le d).eq_or_lt with eq|l
      · exact eq.symm ▸ e
      exact W.weaken e ((typein_lt_typein _).mp (hr l))
    exact local_built edge s f (ih e) b
  | @lim d a _ ih =>
    exact local_sup e ((typein_lt_typein _).mp (hr (Nat.lt_succ_self d))) a fun e i => ih i e

theorem Depth.static {Z : Type} {R' : Z → Z → Prop} [w : IsWellOrder Z R']
    (T : Static (Tower.rel 1) R') (h : Depth d α) : α < typein R' T.p := by
  letI o := IsWellOrder.linearOrder R'
  letI wf : WellFoundedLT Z := ⟨w.wf⟩
  obtain ⟨_,_,_,_,j,n,s,f,hn⟩ := exact_levels T (space (n:=1) le_rfl)
  choose r hr using fun i => typein_surj (Tower.rel 1) (available (2+i))
  have inc : StrictMono (fun i => typein (Tower.rel 1) (r i)) := by
    intro a b l
    dsimp only
    rw [hr,hr]; exact add_lt_add_right (Nat.cast_lt.mpr (by omega)) _
  have h0 : n = r 0 := by
    apply (typein (Tower.rel 1)).injective
    rw [hn,hr];simp [add_assoc,one_add_one_eq_two]
  have a := h.room s f inc h0 (T.initial _)
  have b : More.RoomAt T (α+1) := a.add (.one (T.initial _) s.step)
  exact Order.succ_le_iff.mp b.bound

theorem Depth.bound (h : Depth d α) : α < endpoint 1 := by
  letI : IsWellOrder ℕ (Fair.Lt (Tower.rel 1)) := Tower.wo 2
  exact h.static (Fair.witness (Tower.rel 1))

#print axioms local_sup
#print axioms Depth.crown
#print axioms Depth.bound
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5Tbms
