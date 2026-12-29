import R5NewModesRead

/-! 从内部长度的原守卫取出任意一列的三种初值。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Low
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation R5TranslateVerified
open R5TranslateLow
open R5UpperChecker (emit put)
open GapStudy.RealClock.Syntax (clock cut edge)
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {t : Obj D}
    {L : Obj D → Obj D → Prop} {y g u v : Obj D} {p q x i : M.N}
variable {R} (P : Pool W B F)
    (E : Equations R (Pool.domain F) g (atoms R A B F V L) (Pool.change B F))
    (T : Tags R A B V t)
open Geo
theorem split_index (R : RawModel M.pred) (i : M.N) : i = R.zero ∨ ∃ x, i = R.S x := by
  rw [R.s,R.z]
  have a : Ad R.M (fun i => ∃ x, i = R.M.S x) :=
    R.M.proj (fun h t => Fn.eq (show Fn R.M _ from h) (R.M.succ t))
  have b := R.M.ind ((R.M.idFn.eq (R.M.K 0)).neg.imp a) (fun h => (h rfl).elim) (fun x _ _ => ⟨x,rfl⟩) i
  exact or_iff_not_imp_left.mpr b

variable {d w : M.N} (wg : W.has g)
include P E wg

theorem guard_prefix (c : Guards R d w) (m : mem y (Pool.domain F))
    (a : Sat D g (ga R d w) y) (hi : i<w) : Sat D g (ga R d (R.S i)) y := by
  have r := Mark.id W
  obtain ⟨s,hs,k⟩ := (r.eq (Mark.const (Scope.down P.has m))).sep P.has
  have sy := (k _).mpr ⟨m,rfl⟩
  obtain ⟨b,hb,l⟩ := pull R A guardP.pr d hs wg
  have j (n : M.N) : mem (natObj D n) b ↔ Sat D g (ga R d n) y := by
    rw [l]
    constructor
    · rintro ⟨_,u,e,v⟩
      obtain rfl := nat_inj D e
      exact v _ sy
    intro q
    refine ⟨nat_mem D _,n,rfl,?_⟩
    intro z v
    obtain rfl : z=y := ((k _).mp v).2
    exact q
  have lt (n u : M.N) : mem (natObj D n) (natObj D u) ↔ n < u := by rw [nat_lt,R.less]
  have ih := Scope.down P.nums.omega (nat_mem D i)
  obtain ⟨a',ha,h⟩ := ((Mark.const ih).mem r).sep hb
  have sw := Scope.down P.nums.omega (nat_mem D (R.S w))
  obtain ⟨z,hz,lz,minimal⟩ := well_mem sw a' ha
    ⟨_,(lt _ _).mpr (by rw [R.s]; exact R.M.lt_next w),
      (h _).mpr ⟨(j w).mpr a,(lt _ _).mpr hi⟩⟩
  obtain ⟨z,rfl⟩ := (numbers _).mp ((ordinal_ord _).1 _ (nat_mem D (R.S w)) _ hz)
  have zw := (lt _ _).mp hz
  have iz := (lt _ _).mp ((h _).mp lz).2
  have truth := (j _).mp ((h _).mp lz).1
  rcases split_index R z with rfl|⟨n,rfl⟩
  · rw [R.z] at iz
    exact (not_lt.mpr (R.M.zero i) iz).elim
  have nw : n < w := by
    rw [R.s,R.M.lt_next_iff,R.M.next] at zw
    exact zw
  rw [R.s,R.M.lt_next_iff] at iz
  rcases iz.eq_or_lt with rfl|e
  · exact truth
  rw [c.2 _ nw] at truth
  have below : n < R.S n := by rw [R.s]; exact R.M.lt_next _
  exact (minimal _ ((lt _ _).mpr (below.trans zw)) ((lt _ _).mpr below)
    ((h _).mpr ⟨(j _).mpr ((sat_con E m).mp truth).1,(lt _ _).mpr e⟩)).elim

include T in
theorem typed (c : cover R d p) (m : mem y (Pool.domain F)) (a : Guard R g d p y)
    (i : M.N) (h : i < width R p) :
    (∃ n, Pool.look F false y (natObj D (dest R 0 (init R d) i)) (T.N n)) ∧
    (∃ x, Pool.look F false y (natObj D (dest R 1 (init R d) i)) (T.X x)) ∧
    (∃ f, A.region t f ∧ Pool.look F false y (natObj D (dest R 2 (init R d) i)) (T.Y f)) := by
  have u := guard_prefix P E wg c.2 m a h
  rw [c.2.2 i h,sat_con E m,sat_con E m,sat_con E m] at u
  obtain ⟨a₀,a₁,a₂,_⟩ := c.1.2 i h
  rw [a₀,a₁,a₂]
  let z := first R d i
  obtain ⟨n,k,l⟩ := P.total m false (nat_mem D z)
  obtain ⟨r,j,b⟩ := P.total m false (nat_mem D (R.S z))
  obtain ⟨f,q,e⟩ := P.total m false (nat_mem D (R.S (R.S z)))
  obtain ⟨n,rfl⟩ := (T.gateN _ k).mp ((sat_rel P E _ m k k l l).mp u.2.1)
  obtain ⟨r,rfl⟩ := (T.gateX _ j).mp ((sat_rel P E _ m j j b b).mp u.2.2.1)
  obtain ⟨f,mf,rfl⟩ := (T.gateY _ q).mp ((sat_rel P E _ m q q e e).mp u.2.2.2)
  exact ⟨⟨_,l⟩,⟨_,b⟩,_,mf,e⟩

end R5NewClock.Proof.Low
