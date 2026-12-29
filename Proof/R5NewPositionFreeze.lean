import R5NewPositionTail

/-! 普通名字冻结在同一严格余量之下。 -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO
open R5KBandsIterate R5TriLower
open R5KPriceRanks.Moving (C val)
open scoped Ordinal
noncomputable section
variable {V Y : Diagram} {t p E : C}
local instance : R5KFullRoute.OrderD := ord

theorem use_budget {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop} [IsWellOrder ℕ L]
    {W : Static L ((· < ·) : X → X → Prop)} {G : Next.Root} {a : O}
    (v : 0 < V.length) (h : More.RoomAt W (R V)) (g : Budget W G a)
    (small : a + 1 + 1 + 1 < type L) (r : Path IBLP.D (front G V)) : More.RoomAt W (R (front G V)) := by
  obtain ⟨n,hn⟩ := typein_surj L small
  obtain ⟨j,hj⟩ := typein_surj L ((Order.lt_succ _).trans small)
  have jn := (typein_lt_typein _).mp (hj.trans_lt ((Order.lt_succ _).trans_eq hn.symm))
  intro D u
  have h' : Further.Pool W D j W.p (R V) := fun _ e => h _ e.1
  exact g.pool ((Order.lt_succ _).trans_eq hj.symm) jn (W.initial _) h' v r D ⟨u,fun _ h _ => h⟩

def chain (ys : List Diagram) := ys.foldl (fun G Y => extend Y G) Further.root

/-- 先给统一的输入界，再选共同严格余量，末后才选附图、顺序和长度。 -/
theorem uniform {b : O} (e : Anchor 2 t p E) (hb : b < pos ord p) :
    ∃ c < pos ord p, ∀ {V : Diagram} {ys : List Diagram},
      0 < V.length → R V ≤ b → (∀ Y ∈ ys, Path IBLP.D Y ∧ R Y ≤ b) →
      Path IBLP.D (front (chain ys) V) → R (front (chain ys) V) ≤ c := by
  have rootEdge : Root p p E := e.down.down
  have f : R four < pos ord p := (OrdinalBridge.Upstream.F_lt_J 0).trans
    (YNext.Omega.J_upper.trans_lt (rootEdge.starts ord))
  let a := max (R four) b
  let d := OneY.PairPTO.epsilonAbove a
  have hi : d < pos ord p := by
    have h := rootEdge.closed ord (max_lt f hb) (show (0 : O) < pos ord p from bot_le.trans_lt f)
    rw [R5KBandsIterate.zero] at h;exact h
  have h := OneY.PairPTO.epsilonAbove_lt a
  have small : R four < d := (le_max_left _ _).trans_lt h
  have u : b < d := (le_max_right _ _).trans_lt h
  have w := R5Tbms.four_facts.1.trans small
  have o := one_lt_omega0.trans w
  have eq : ω ^ d = d := OneY.PairPTO.epsilonAbove_fixed _
  have add := isPrincipal_add_omega0_opow d
  have mul := isPrincipal_mul_omega0_opow_opow d
  rw [eq] at add
  rw [eq,eq] at mul
  have cost := add (add small o) o
  obtain ⟨L,wo,hl⟩ := labels w.le (hi.trans (under ord p))
  obtain ⟨z,hz⟩ := R5KBandsIterate.name ord (hi.trans (under ord p))
  choose g hg using fun i => R5KBandsIterate.name ord (((typein_lt_type L i).trans_eq hl).trans (hi.trans (under ord p)))
  let F : Labels L z := ⟨g,fun {i j} h => (inc ord).lt_iff_lt.mp (by rw [hg,hg];exact (typein_lt_typein L).mpr h),
    fun i => (inc ord).lt_iff_lt.mp (by rw [hg,hz];exact (typein_lt_type L i).trans_eq hl)⟩
  have zp := (inc ord).lt_iff_lt.mp (hz.trans_lt hi)
  obtain ⟨x,xp,h,zx⟩ := e.down.drop zp zp
  let W := F.freeze zx h.down
  refine ⟨pos ord W.p,inc ord xp,?_⟩
  intro V ys v hv valid r
  have base := More.RoomAt.height_of W ((add (hv.trans_lt u) o).trans_eq hl.symm)
  have fourSmall := small
  have run (G : Next.Root) {a : O} (small : a < d) (g : Budget W G a) :
      ∃ j < d, Budget W (ys.foldl (fun F Y => extend Y F) G) j := by
    clear r
    induction ys generalizing G a with
    | nil => exact ⟨_,small,g⟩
    | cons Y ys ih =>
      obtain ⟨py,ry⟩ := valid Y List.mem_cons_self
      have l : fee Y < d := mul fourSmall
        (((isNormal_opow one_lt_omega0).strictMono (ry.trans_lt u)).trans_eq eq)
      exact ih (fun Y i => valid _ (List.mem_cons_of_mem _ i)) _ (add small l) (paid py g)
  obtain ⟨_,hj,budget⟩ := run Further.root cost (initial W (cost.trans_eq hl.symm))
  exact (use_budget v base budget ((add (add (add hj o) o) o).trans_eq hl.symm) r).bound

theorem freeze (e : Anchor 2 t p E) (v : 0 < V.length) (hv : R V < pos ord p)
    (y : Path IBLP.D Y) (hy : R Y < pos ord p)
    (r : Path IBLP.D (front (extend Y Further.root) V)) : R (front (extend Y Further.root) V) < pos ord p := by
  obtain ⟨c,hc,u⟩ := uniform e (max_lt hv hy)
  exact (u (ys:=[Y]) v (le_max_left _ _) (by simpa using And.intro y (le_max_right (R V) (R Y))) r).trans_lt hc

#print axioms uniform
#print axioms freeze
end
end OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
