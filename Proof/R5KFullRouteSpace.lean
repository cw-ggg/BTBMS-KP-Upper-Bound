import R5KFullRouteLimit

/-! The first three columns suffice. Cut only the second positive column,
then keep as many copies as desired above the new restart tape. -/
set_option autoImplicit false
noncomputable section
namespace R5KFullRoute
open R5KLowerRestart R5KLowerRestart.Route Price Ordinal
open BTBMS QB QB.History QB.History.Phys
open R5KLowerGap (star starStd tip Segment earlier)

def base := forest startTape 3

theorem base_lt : base < star := by decide +kernel

theorem base_std : IsStd base := (trim (T := startTape) (by decide : 3 ≤ 4) starStd).std starStd

def cut : Segment := ⟨⟨base,base_std⟩,base_lt⟩

/-- The witness below the three-column prefix is common to all routes. -/
theorem room (n : ℕ) : ∃ U, NonemptyReach base (forest U (4+n)) ∧
    ∀ G, Initial G → Ready G 1 (forest U 4) := by
  letI := R5KLowerPrice.Bridge.native
  have pay : Link startTape Price.top 2 1 := .one List.mem_cons_self (by decide) le_rfl
  have g : Good startTape 3 := fun i h => start_good i (by omega)
  obtain ⟨U,h⟩ := expose base_std g pay (mark_fits _) mark_top (Nat.zero_lt_succ (n+1))
  have len : 2+(n+1+1)*(2-1) = 4+n := by omega
  refine ⟨U,len ▸ h.path,?_⟩
  intro G ini
  have one : Link U Price.top 1 0 := h.left.link
    (Link.one List.mem_cons_self (by decide) le_rfl) (by decide)
  have two : Link U mark 2 1 := h.saved le_rfl (pay.weaken mark_top.le)
  have three : Link U mark 3 2 := by
    obtain ⟨δ,L,k,s,r⟩ := h.data
    have t := lift_mono 1 1 k
    rw [lift_fixed (mark_fits _)] at t
    have e := List.mem_map_of_mem (f := moved 1 1) s.sends
    have eq : U 3 = L.map (moved 1 1) := (r.2 1 (by omega)).1
    rw [← eq] at e
    exact .one e (by decide) t
  have both (i) (u : i < G.width) : Link U mark 2 (unitSite i) := by
    rw [ini.width] at u
    rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl
    · exact two.trans (one.weaken mark_top.le)
    exact two
  refine ⟨U,unitSite,2,3,rfl,fun i l => h.good i (by omega),?_,three⟩
  refine ⟨fun i u => (both _ u).lt,?_,?_,fun i u => (both i u).weaken help_mark.le,
    fun i u _ => both i u⟩
  · intro i j p r
    obtain ⟨u,v,_⟩ := G.valid r
    rw [ini.width] at v
    rw [show i = 0 by omega,show j = 1 by omega,tag_unit]
    exact one.weaken (ini.first r)
  intro i j l b
  rw [ini.width] at b
  rw [show i = 0 by omega,show j = 1 by omega]
  exact one.weaken mark_top.le

variable (ac : Acc BTBMS.Std.lt tip) (P : Route) (o : IsWellOrder (Set.Iio P.last) (· < ·))

abbrev height (z : Segment) := @typein _ earlier (R5KLowerGap.localOrder ac) z

theorem active_bound (z : Segment) (h : P.physical.active 0 P.last z.val.val) :
    OT P o ≤ height ac z := by
  letI := R5KLowerGap.localOrder ac
  letI := o
  let A := {v : Segment // earlier v z}
  let r := Subrel earlier (fun v => earlier v z)
  let cells (x : Set.Iio P.last) : Set A := {v | ∃ s, P.physical.active s x.val v.val.val.val}
  have non (x : Set.Iio P.last) : (cells x).Nonempty := by
    obtain ⟨F,st,l,p⟩ := P.physical.descend h z.val.property x.property
    exact ⟨⟨⟨⟨F,st⟩,l.trans z.property⟩,l⟩,p⟩
  have wf : WellFounded r := (inferInstance : IsWellOrder A r).wf
  choose e mem least using fun x => wf.has_min (cells x) (non x)
  have inc {x y : Set.Iio P.last} (lt : x < y) : r (e x) (e y) := by
    obtain ⟨s,k⟩ := mem y
    obtain ⟨F,st,l,p⟩ := P.physical.descend (y := x.val) k (e y).val.val.property lt
    let v : A := ⟨⟨⟨F,st⟩,l.trans (e y).val.property⟩,l.trans (e y).property⟩
    exact lt_of_le_of_lt (not_lt.mp (least x v p)) l
  let E := RelEmbedding.ofMonotone (r := (· < ·)) (s := r) e (fun _ _ k => inc k)
  exact E.ordinal_type_le.trans_eq (type_subrel earlier z)

private theorem longer (U : Tape) (i : ℕ) : forest U i < forest U (i+1) := by
  rw [forest_succ]
  change Tree.cmpCols compare (tapeCols U i) (tapeCols U i ++ [_]) = .lt
  generalize tapeCols U i = L
  induction L with
  | nil => rfl
  | cons a t ih => rw [List.cons_append,Tree.cmpCols,Tree.cmpCol_self,Ordering.eq_then,ih]

theorem margin : OT P o + omega0 ≤ height ac cut ∧ height ac cut < R5KLowerGap.rho ac := by
  letI := R5KLowerGap.localOrder ac
  refine ⟨le_of_not_gt ?_,typein_lt_type earlier cut⟩
  intro l
  obtain ⟨b,v,k⟩ := ((isNormal_add_right (OT P o)).lt_iff_exists_lt isSuccLimit_omega0).mp l
  obtain ⟨n,rfl⟩ := lt_omega0.mp v
  obtain ⟨U,a,h⟩ := room n
  have lt (i : ℕ) (u : i ≤ n) : forest U (4+i) < base :=
    R5KUpper.reach_lt base_std (by decide) (pos_trans a
      (trim (Nat.add_le_add_left u _) (a.reach.std base_std)))
  let f (i : ℕ) (u : i ≤ n) : Segment := ⟨⟨forest U (4+i),
    (trim (Nat.add_le_add_left u 4) (a.reach.std base_std)).std (a.reach.std base_std)⟩,
    (lt i u).trans base_lt⟩
  have upto (i) (u : i ≤ n) : OT P o + i ≤ height ac (f i u) := by
    induction i with
    | zero =>
      rw [Nat.cast_zero,add_zero]
      exact active_bound ac P o _ ⟨le_rfl,h _ P.start⟩
    | succ i ih =>
      rw [Nat.cast_succ,← add_assoc]
      exact Order.succ_le_iff.mpr ((ih (by omega)).trans_lt
        ((typein_lt_typein earlier).mpr (longer U (4+i))))
  have finish : height ac (f n le_rfl) < height ac cut := (typein_lt_typein earlier).mpr (lt n le_rfl)
  exact k.not_ge ((upto n le_rfl).trans finish.le)

#print axioms room
#print axioms margin
end R5KFullRoute
