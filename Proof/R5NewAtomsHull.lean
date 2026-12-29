import R5NewAtoms
import R5NewClockReady

/-! 同一截断逐个包含三个标签的值及内部赋值图。 -/
set_option autoImplicit false
namespace R5NewAtoms
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA
open R5NewClock R5NewClock.Proof
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {H : Ground A.view} {K : Space D} {a t : Obj D} {F : Bool → Obj D}

/-- 族分量只使用区域内的值。配对闭包不要求所有族构成的集合属于截断。 -/
theorem base_sub (h : Cut.Hull A H K a t) : Sub (base R A t) t := by
  have tag (n : ℕ) {x : Obj D} (m : mem x t) : mem (tagged R n x) t :=
    h.rich.pair _ _ (h.base.1 _ (nat_mem D _)) m
  intro z m
  rcases (mem_base R A h.rich.has z).mp m with ⟨i,rfl⟩ | ⟨x,rfl⟩ | ⟨f,u,rfl⟩
  · exact tag 0 (h.base.1 _ (nat_mem D i))
  · exact tag 1 (h.base.2 _ x.property)
  exact tag 2 u

theorem domains_sub (h : Cut.Hull A H K a t) : ∀ b, Sub (domains A (base R A t) b) t
  | false => base_sub R A h
  | true => h.base.2

/-- 小表的静态参数可直接取原个体赋值图，即使图中含有族值。 -/
theorem maps_sub (h : Cut.Hull A H K a t) (P : Pool W (domains A (base R A t)) F) (b : Bool) :
    Sub (F b) t := by
  intro g m
  obtain ⟨w,r⟩ := ((P.maps b).2 g).mp m
  exact h.graph (domains_sub R A h b) w r

theorem assignment (h : Cut.Hull A H K a t) (P : Pool W (domains A (base R A t)) F)
    {y : Obj D} (m : mem y (Pool.domain F)) : mem y t :=
  h.assignment P (domains_sub R A h) m

end R5NewAtoms
