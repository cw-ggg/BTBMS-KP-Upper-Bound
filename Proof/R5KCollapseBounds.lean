import R5KCollapseReflect

/-! Two singleton reflections, with a common pair below the old zero. -/
set_option autoImplicit false
namespace R5KCollapse
open QB QB.History QB.History.Phys Price
variable {n i k s a b : ℕ} {p q : Price}

theorem top_next (i : ℕ) : Price.top i < Price.top (i+1) := by
  rw [lt_iff]; change Below NLT (Z i) (Z (i+1))
  have e : Z (i+1) = (Z i : Word ℕ) ++ [⟨some (i+1),.pos 0⟩] := by
    unfold Z; rw [List.range_succ (n := i+1),List.map_append,List.map_singleton]
  rw [e]; simpa using (lex_prefix (Z i) (show Below NLT [] [⟨some (i+1),.pos 0⟩] from .nil))

theorem top_increasing : StrictMono Price.top := strictMono_nat_of_lt_succ top_next

namespace Route
variable (P : Route n)

def Has (x y : P.Name) (p : Price) := ∃ s a b,
  Paid (P.graph s) a b p ∧ P.node s a = x ∧ P.node s b = y

theorem single (h : P.Fair) (v : Paid (P.graph s) a b p) (high : mark < p)
    (less : q < p) (fit : FitsAt 0 q) :
    ∃ x, x < P.node s a ∧ P.Has x (P.node s a) q := by
  let J : Job := ⟨a,b,p,[(a,q)]⟩
  have valid : J.Valid (P.graph s) := by
    refine ⟨high,v,?_⟩
    intro w hw
    change w ∈ [(a,q)] at hw
    obtain rfl := List.mem_singleton.mp hw
    obtain ⟨_,u,k,l⟩ := v
    exact ⟨⟨fit.mono (Nat.zero_le _),_,k,less.le.trans l⟩,less⟩
  obtain ⟨t,le,_,e⟩ := h.serve valid s
  let z := P.carry s t
  let r := P.step t
  have ec : r.c = z a := congrArg Job.c e
  have step : P.node (t+1) r.u = P.node s a := by
    rw [← r.at_cut,ec]
    exact (P.node_step (P.follow_width le (v.bounds.1.trans v.bounds.2))).trans
      (P.forward le (v.bounds.1.trans v.bounds.2))
  have fixed : tag z q = q := by
    apply Price.ext
    rw [← show (tag unitSite q).word = q.word by rw [tag_unit]]
    apply List.map_congr_left
    rintro ⟨i,d⟩ m
    cases d with
    | label j => exact (Nat.not_lt_zero _ (fit j ⟨_,m,rfl⟩)).elim
    | _ => rfl
  have req : (r.c,q) ∈ r.requests := by
    change (r.c,q) ∈ (P.step t).job.req
    rw [ec,e]
    exact List.mem_map.mpr ⟨(a,q),List.mem_cons_self,Prod.ext rfl fixed⟩
  have k := (h.full t).ends req
  refine ⟨P.node (t+1) r.c,?_,t+1,r.c,r.u,⟨fit.mono (Nat.zero_le _),_,k,le_rfl⟩,rfl,step⟩
  rw [← step]; exact P.node_strict r.lt ((P.graph _).valid k).2.1

/-- The entire permanent order fits strictly below the physical endpoint. -/
theorem order (w : IsWellOrder R4Forest.Below (· < ·)) : IsWellOrder P.Name (· < ·) where
  wf := P.wf w
  trichotomous := fun _ _ h k => le_antisymm (not_lt.mp k) (not_lt.mp h)

theorem strict (w : IsWellOrder R4Forest.Below (· < ·)) :
    @Ordinal.type P.Name (· < ·) (P.order w) < R4Forest.strictRank w := by
  letI := P.order w
  letI := w
  obtain ⟨f,h⟩ := P.embedding w
  let z : R4Forest.Below := ⟨_,(R4Forest.child_spec (n+2)).2⟩
  let tip : R4Forest.Below := ⟨_,(R4Forest.child_spec (BTBMS.Scan.mu z.val+1)).2⟩
  let g (a : P.Name) : Set.Iio tip :=
    ⟨R4Forest.inclusion _ (f a),(f a).property.2.trans_lt (R4Forest.qb_cover z.property.1 z.property.2)⟩
  have m : StrictMono g := fun _ _ l => h l
  have e : ((· < ·) : P.Name → P.Name → Prop) ↪r ((· < ·) : Set.Iio tip → Set.Iio tip → Prop) :=
    ⟨⟨g,m.injective⟩,m.lt_iff_lt⟩
  let cut := PrincipalSeg.ofElement (α := R4Forest.Below) (· < ·) tip
  letI : IsWellOrder (Set.Iio tip) (· < ·) := {
    wf := cut.toRelEmbedding.wellFounded w.wf
    trichotomous := fun _ _ h k => le_antisymm (not_lt.mp k) (not_lt.mp h) }
  exact e.ordinal_type_le.trans_lt (Ordinal.type_lt_iff.mpr ⟨cut⟩)

end Route
namespace FairRun

/-- A single pair pays every smaller price without external support. -/
theorem two_points (n : ℕ) : let P := route (n+2)
    ∃ x v, x < v ∧ v < P.node 0 0 ∧
      ∀ q, FitsAt 0 q → q < Price.top (n+1) → P.Has x v q := by
  let P := route (n+2)
  have paid : Paid (P.graph 0) 0 1 (Price.top (n+3)) :=
    ⟨top_fits _ _,Price.top (n+3),⟨rfl,rfl,rfl⟩,le_rfl⟩
  obtain ⟨v,m,t,a,b,e,w,_⟩ := P.single (fair _) paid (mark_top _) (top_next (n+2)) (top_fits _ _)
  obtain ⟨x,l,s,i,j,⟨_,u,h,k⟩,f,g⟩ := P.single (fair _) e (mark_top _) (top_next (n+1)) (top_fits _ _)
  exact ⟨x,v,w ▸ l,m,fun q fit le => ⟨s,i,j,⟨fit.mono (Nat.zero_le _),u,h,le.le.trans k⟩,f,g.trans w⟩⟩

end FairRun
#print axioms FairRun.two_points
#print axioms Route.strict
end R5KCollapse
