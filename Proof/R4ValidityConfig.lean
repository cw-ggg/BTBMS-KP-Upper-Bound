import R4ValiditySegment
import BTBMS.Main

/-! Local form of the final descent argument. Cofinality ranges over **all**
standard forests. Only the cap itself needs an initial configuration. -/
set_option autoImplicit false
namespace R4Validity
open BTBMS BTBMS.Hier BTBMS.Packet BTBMS.Descent WeakE
universe u

private theorem empty_acc (b : BTBMS.Std) (h : b.1 = Tree.empty) : Acc BTBMS.Std.lt b := by
  refine .intro b fun c l => ?_
  change c.1 < b.1 at l
  rw [h] at l
  by_cases hc : c.1 = Tree.empty
  · exact (lt_irrefl _ (hc ▸ l : Tree.empty < Tree.empty)).elim
  exact (lt_asymm l (Forest.empty_lt hc)).elim

theorem acc_below (I : Interface.{u}) {a : Forest} (ha : IsStd a)
    {α : Role → Ordinal.{u}} (hc : IsConfig I.toPrims a α)
    (b : BTBMS.Std) (hb : b.1 ≤ a) : Acc BTBMS.Std.lt b := by
  induction hθ : cfgMax a α using WellFoundedLT.induction generalizing a α b with
  | ind θ ih =>
    refine .intro b fun c l => ?_
    by_cases h0 : c.1 = Tree.empty
    · exact empty_acc c h0
    have lt : c.1 < a := lt_of_lt_of_le l hb
    obtain ⟨n,z,hz,le,_⟩ := Closure.cofinal c.2 (Closure.std_inL ha) lt
    have pos := Forest.empty_lt h0
    have ane : a ≠ Tree.empty := (pos.trans lt).ne'
    have zne : z ≠ Tree.empty := (pos.trans_le le).ne'
    obtain ⟨γ,hg,sm⟩ := strictDescent I a z n α ha ane hc hz zne
    exact ih _ (sm.trans_eq hθ) (.expand n ha hz) hg c le rfl

theorem of_config (I : Interface.{u}) {a : Forest} (ha : IsStd a) (h : endpoint ≤ a)
    (config : ∃ α, IsConfig I.toPrims a α) : IsWellOrder Segment prior := by
  obtain ⟨α,hα⟩ := config
  apply of_endpoint
  exact acc_below I ha hα (read topPoint) (by rw [read_top]; exact h)

/-- The local seed route needs only Mahlo level 2, independent of other seeds. -/
theorem of_seed (h : ∃ κ : Cardinal.{u}, IsWeaklyMahlo 2 κ) : IsWellOrder Segment prior :=
  of_config jInterface (.seed 3) (endpoint_lt_cap.trans cap_lt_seed).le
    (seed_config jInterface 3 h)

/-- The cap, unlike L₃, has three slots at the same column. -/
private def lastSlot (i : Nat) : Role := .slot ⟨seedCol 2, i⟩
private def capRoles := [seedA 0,seedA 1,seedU 1,seedA 2,lastSlot 0,lastSlot 1,lastSlot 2]
private def capGraph : List (BaseAtom Role) :=
  capRoles.map BaseAtom.lim ++
  (capRoles.zip capRoles.tail).map (fun xy => BaseAtom.lt xy.1 xy.2) ++
  [.elem (seedA 0) (seedA 1),.edge (seedU 1) (seedA 1) (seedA 0),
   .edge (seedU 1) (seedA 1) (seedA 0)] ++
  [0,1,2].flatMap (fun i => [.edge (lastSlot i) (seedA 2) (seedA 1),
                            .edge (lastSlot i) (seedA 2) (seedU 1)])

private theorem graph_cap : graph cap = capGraph := by decide +kernel

private def assign (x a v b p q r : Ordinal.{u}) : Role → Ordinal.{u}
  | .ord c => if c = seedCol 0 then x else if c = seedCol 1 then a else b
  | .slot e => if e.col = seedCol 1 then v else if e.idx = 0 then p else if e.idx = 1 then q else r

/-- The short diagram for the cap. Two top edges each supply all three
slots by restricting their environment. -/
theorem cap_config (I : Interface.{u}) {x a v b p q r : Ordinal.{u}}
    (base : I.Edge v a x) (lo : I.Edge r b a) (hi : I.Edge r b v)
    (lp : IsLim p) (lq : IsLim q) (bp : b < p) (pq : p < q) (qr : q < r) :
    ∃ α, IsConfig I.toPrims cap α := by
  refine ⟨assign x a v b p q r, ?_⟩
  have ⟨lx,la,lv⟩ := I.edge_lim base
  have ⟨_,lb,lr⟩ := I.edge_lim lo
  have ⟨xa,av⟩ := I.edge_lt base
  have vb := (I.edge_lt hi).1
  have pa := I.edge_restrict lo lp bp (pq.trans qr).le
  have pv := I.edge_restrict hi lp bp (pq.trans qr).le
  have qa := I.edge_restrict lo lq (bp.trans pq) qr.le
  have qv := I.edge_restrict hi lq (bp.trans pq) qr.le
  have ea := I.edge_elem_low base
  unfold IsConfig
  rw [graph_cap]
  intro d hd
  simp only [capGraph, capRoles, List.zip_cons_cons, List.zip_nil_right, List.tail_cons,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hd
  repeat' first | apply Or.elim hd <;> clear hd <;> intro hd | (subst d; assumption)

/-- The three edges can be provided independently of any cardinal hypothesis. -/
theorem of_edges (I : Interface.{u}) {x a v b p q r : Ordinal.{u}}
    (base : I.Edge v a x) (lo : I.Edge r b a) (hi : I.Edge r b v)
    (lp : IsLim p) (lq : IsLim q) (bp : b < p) (pq : p < q) (qr : q < r) :
    IsWellOrder Segment prior :=
  of_config I cap_std endpoint_lt_cap.le (cap_config I base lo hi lp lq bp pq qr)

/-- Only a weakly 1-Mahlo cardinal is used. Its club supplies the two top
edges with a common environment above three successive limits. -/
theorem of_weaklyMahlo (h : ∃ κ : Cardinal.{u}, IsWeaklyMahlo 1 κ) :
    IsWellOrder Segment prior := by
  obtain ⟨κ,hκ⟩ := h
  have lk := isLim_ord hκ.uncountable_regular.1
  obtain ⟨lp,bp⟩ := isLim_add_omega lk.2.le
  obtain ⟨lq,pq⟩ := isLim_add_omega lp.2.le
  obtain ⟨lr,qr⟩ := isLim_add_omega lq.2.le
  obtain ⟨a,v,ha,hv,h1,h2,_⟩ := mahlo_chain jInterface 1 κ _ hκ lr ((bp.trans pq).trans qr)
  have low := h1 1 le_rfl
  have high := h2 1 le_rfl le_rfl
  rw [ha,hv] at low high
  exact of_edges jInterface (h1 0 (by decide)) low high lp lq bp pq qr

#print axioms acc_below
#print axioms of_config
#print axioms of_seed
#print axioms graph_cap
#print axioms cap_config
#print axioms of_edges
#print axioms of_weaklyMahlo
end R4Validity
