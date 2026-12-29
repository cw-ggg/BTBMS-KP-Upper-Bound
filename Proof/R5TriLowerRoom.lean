import R5TriLowerStatic
import R5TbmsReopen
import OrdinalBridge.Upstream

/-! 一个普通名字给出整个重启族的共同严格余量。 -/
set_option autoImplicit false
noncomputable section
namespace R5TriLower
open IBLP IBLP.WF030 IBLP.Shift Ordinal TBMS.PTO
open OrdinalBridge.TbmsLower.Higher.Multi OrdinalBridge.TbmsLower.Higher OrdinalBridge.TbmsLower
open R5KLowerRestart R5KLowerRestart.FairRun R5KBandsIterate
open R5KPriceRanks.Moving (C val)
open scoped Ordinal

local instance : R5KFullRoute.OrderD := ord

theorem labels {a : O} (lo : ω ≤ a) (hi : a < A) :
    ∃ L : ℕ → ℕ → Prop, ∃ _ : IsWellOrder ℕ L, type L = a := by
  obtain ⟨x,h⟩ := name ord hi
  let Z := {z : C // z < x}
  choose f hf using fun i => name ord (((natCast_lt_omega0 i).trans_le lo).trans hi)
  let u : ℕ → Z := fun i => ⟨f i,(inc ord).lt_iff_lt.mp (by rw [hf,h];exact (natCast_lt_omega0 i).trans_le lo)⟩
  letI : Countable X := Function.Injective.countable (f:=fun x : X => (x.born,x.original))
    (fun _ _ l => Route.Name.ext (Prod.mk.inj l).1 (Prod.mk.inj l).2)
  letI := Encodable.ofCountable Z
  letI := Infinite.of_injective u (by
    intro i j e
    exact Nat.cast_injective (R:=O) ((hf i).symm.trans ((congrArg (pos ord) (congrArg Subtype.val e)).trans (hf j))))
  letI := Denumerable.ofEncodableOfInfinite Z
  let e := (Denumerable.eqv Z).symm
  let r := Subrel ((· < ·) : C → C → Prop) (· < x)
  exact ⟨e ⁻¹'o r,inferInstance,(type_preimage r e).trans ((type_subrel _ _).trans h)⟩

theorem local_room {a : O} {p E t : C} (e : Anchor 2 t p E) (ha : a < pos ord p) :
    ∃ b < pos ord p, ∀ {G m t V}, R5Tbms.Reopen a G m t V → R5Tbms.Reusable G → Path IBLP.D V → R V ≤ b := by
  have r : Root p p E := e.down.down
  have f : R four < pos ord p := (OrdinalBridge.Upstream.F_lt_J 0).trans (YNext.Omega.J_upper.trans_lt (r.starts ord))
  have w := R5Tbms.four_facts.1
  let v := max (R four) a
  let d := OneY.PairPTO.epsilonAbove v
  have hi : d < pos ord p := by
    have h := r.closed ord (max_lt f ha) (show (0 : O) < pos ord p from bot_le.trans_lt f)
    rw [R5KBandsIterate.zero] at h; exact h
  have h := OneY.PairPTO.epsilonAbove_lt v
  have u : R four < d := (le_max_left _ _).trans_lt h
  have small : a < d := (le_max_right _ _).trans_lt h
  have add := isPrincipal_add_omega0_opow d
  rw [show ω ^ d = d from OneY.PairPTO.epsilonAbove_fixed _] at add
  obtain ⟨L,wo,eq⟩ := labels (w.trans u).le (hi.trans (under ord p))
  obtain ⟨z,hz⟩ := name ord (hi.trans (under ord p))
  choose f hf using fun i => name ord (((typein_lt_type L i).trans_eq eq).trans (hi.trans (under ord p)))
  let F : Labels L z := ⟨f,fun {i j} h => (inc ord).lt_iff_lt.mp (by rw [hf,hf];exact (typein_lt_typein L).mpr h),
    fun i => (inc ord).lt_iff_lt.mp (by rw [hf,hz];exact (typein_lt_type L i).trans_eq eq)⟩
  have zp := (inc ord).lt_iff_lt.mp (hz.trans_lt hi)
  obtain ⟨x,xp,h,zx⟩ := e.down.drop zp zp
  let W := F.freeze zx h.down
  obtain ⟨_,_,_,_,_,s,fund,_⟩ := R5Tbms.reopen_levels W ((add u u).trans_eq eq.symm)
  obtain ⟨j,hj⟩ := typein_surj L (small.trans_eq eq.symm)
  obtain ⟨n,hn⟩ := typein_surj L ((add small (one_lt_omega0.trans (w.trans u))).trans_eq eq.symm)
  have l := (typein_lt_typein L).mp (hj.trans_lt ((Order.lt_succ _).trans_eq hn.symm))
  have base : More.RoomAt W a := by
    intro D g
    obtain ⟨x,y,gx,gy,xy,yp⟩ := Higher.pair (W.initial _) l g
    exact ⟨{x,y},by simp [Higher.All,gx,gy],by simp [OrdinalBridge.TbmsLower.Below,W.valid yp,W.valid (W.trans xy yp)],height xy hj.ge⟩
  refine ⟨pos ord W.p,inc ord xp,?_⟩
  intro G m t V r g p
  have b : More.RoomAt W (R V) := fun D e => (r.board s fund base D e).close s (fund _ g) e p
  exact b.bound

theorem room {a : O} (ha : a < A) :
    ∃ b < A, ∀ {G m t V}, R5Tbms.Reopen a G m t V → R5Tbms.Reusable G → Path IBLP.D V → R V ≤ b := by
  obtain ⟨z,hz⟩ := name ord ha
  obtain ⟨p,E,e,l⟩ := supply 9 [z]
  obtain ⟨b,u,g⟩ := local_room (anchor (k:=2) e) (hz.symm.trans_lt (inc ord (l _ List.mem_cons_self)))
  exact ⟨b,u.trans (under ord p),g⟩

#print axioms local_room
#print axioms labels
#print axioms room
end R5TriLower
