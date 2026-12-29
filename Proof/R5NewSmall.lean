import R5NewSmallRead
import R5NewAligned

/-! 同一截断上的两类概括及好钟递归。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Low.Small
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation
open R5TranslateVerified (dep)
open R5NewAtoms
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} (A : Frame W)
    {X : Type} {τ : Input D X} {f g i z : X → Obj D}
open R5TranslateLow
variable {R A} {H : Ground A.view} {K : Space D} {t u y z v g : Obj D}
    {B F : Bool → Obj D} {L : Obj D → Obj D → Prop} {b p : M.N}
variable (h : Cut.Hull A H K u t) (ready : Ready R A H t) (s : Schemas W 1)
    (d : B false = base R A t) (P : Pool W B F)
    (wg : W.has g) (E : Equations R (Pool.domain F) g (atoms R A B F (V R A t) L) (Pool.change B F))
include h ready s d P wg E

theorem sections : ∀ k, CA R k b p → CAData (R5NewAtoms.tags R A h.rich.has d) F g k b := by
  intro k ca y m _
  let j := Tagged.KindIndex k
  let q := moved R false R.zero b
  let x := fresh R q
  let e := bind R j (init R (R.S (dep R q))) x
  let c := code R e q
  obtain ⟨a,o,S,tables⟩ := ready
  obtain ⟨r,l,hr,hs⟩ := capture h P d m
  let data := pack R r R.zero R.zero x j
  have w : WithinSet t (source D) data := inside h l _ _ _ _
  have r₀ := Scope.down S.maps.1 S.start
  have sec := (tables data w c).1 (if j=0 then omegaObj D else A.set)
    (by split <;> simp)
  refine ⟨query R A a o data c o o,sec,?_⟩
  intro v _ u u₀
  have read (z : Obj D) (z₀ : W.has z) (y' : Obj D) (y₀ : Write B F u x (tagged R j z) y') :
      query R A a o data c o o z ↔ Sat D g c y' := by
    obtain ⟨T,l₀,k₀,e₀⟩ := realize s h.rich.has d S hr w r₀ r₀ z₀ c
    refine k₀.trans (aligned P wg E T ca.1 (rootCall ca.2.2.2.1) y₀.1 l₀ ?_)
    intro k hk i hi _
    have bound := ca_dest ca k hk i hi
    refine ⟨bound,fun v m r => e₀ _ (nat_mem D _) v m (ca_override P hs u₀ y₀ ?_ m r)⟩
    exact lt_of_le_of_lt (by rw [R.z]; exact R.M.zero _) bound
  constructor
  · intro hj i z l
    apply read _ (Scope.down A.nums.omega (nat_mem D i))
    rw [show j = 0 from hj]
    exact l
  intro hj i z l
  apply read _ (Scope.down A.power.1 i.property)
  rw [show j = 1 from hj]
  exact l

theorem matrix : let m := moved R true R.zero b
    Clock R b p → Spine R m → ∀ y, mem y (Pool.domain F) →
      Guard R g (dep R (ax R m)) (ax R m) y →
        ClockRead (R5NewAtoms.tags R A h.rich.has d) H F g m y := by
  intro q clock sp y m _
  let c := code R (e₄ R q) q
  obtain ⟨a,o,S,tables⟩ := ready
  obtain ⟨r,l,hr,hs⟩ := capture h P d m
  let data := pack R r (Hname R q) (iname R q) (xname R q) 1
  have w : WithinSet t (source D) data := inside h l _ _ _ _
  refine ⟨query R A a o data c,(tables data w c).2,?_⟩
  intro f _ u u₀ i v v₀ h' _ w' w₀ x z z₀
  obtain ⟨T,l₀,k₀,e₀⟩ := realize s h.rich.has d S hr w h'.property.1
    (Scope.down A.power.1 i.property) (Scope.down A.power.1 x.property) c
  refine k₀.trans (aligned P wg E T clock.1 sp.matrix z₀.1 l₀ ?_)
  intro k hk j hj n
  obtain ⟨_,ord,_,bound⟩ := clock_dest sp
  obtain ⟨lt,ne⟩ := bound k hk j hj (fun v => n ⟨rfl,v⟩)
  exact ⟨lt,fun v m r => e₀ _ (nat_mem D _) v m
    (clock_override P hs u₀ v₀ w₀ z₀ ord.ne ne m r)⟩

end R5NewClock.Proof.Low.Small
