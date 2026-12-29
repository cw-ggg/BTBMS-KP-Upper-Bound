import R5KLowerGapGraph

/-! Exact limit of the old physical route as a candidate for the new public arena. -/
set_option autoImplicit false
namespace R5KLowerGap.Ordinary
open R5KWorlds R5KCollapse R5KCollapse.Price R5KTriple QB QB.History NumF
open BTBMS Ordinal OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin GapStudy.Separation R4Logic
variable {n : ℕ} {P : Route n}

theorem bounded (P : Route n) {s i j : ℕ} {q : Price} (g : (P.graph s).reg i j q) :
    q ≤ Price.top (n+1) := by
  induction s generalizing i j q with
  | zero => exact P.start.first g
  | succ s ih =>
    rcases (P.step s).source g with ⟨_,_,_,r,_,_,l⟩|⟨_,r,_,l⟩|⟨p,r,_,l⟩
    · have t := (tag_lt (P.step s).job.old).monotone (ih r)
      rw [tag_top] at t
      exact l.trans t
    · exact l.trans (ih r)
    obtain ⟨_,_,h,k⟩ := ((P.step s).legal (i,p) r).1
    exact l.trans (k.trans (ih h))

theorem capped {i : ℕ} {x y : P.Name} (e : E P (Z i) x y) : i ≤ n+1 := by
  have first : ∃ z, P.Edge x z (Z i) := by
    induction e with
    | single t => exact ⟨_,t⟩
    | tail _ _ ih => exact ih
  obtain ⟨_,s,u,v,p,h,_,_,eq⟩ := first
  have w := Route.visible_at h eq
  have z := w.inverse id
  rw [rename_Z] at z
  have t : Price.top i = p := by
    apply Price.ext
    change _ = (tag unitSite p).word at z
    rw [tag_unit] at z
    exact z
  obtain ⟨_,_,r,k⟩ := h
  exact top_increasing.le_iff_le.mp (t.le.trans (k.trans (bounded P r)))

theorem noFixed (P : Route n) (L : ℕ) : ¬∀ k, ∃ w : World P, PaidAt L k w := by
  intro h
  obtain ⟨_,_,_,e⟩ := h (n+2)
  have lt := capped e
  unfold bank at lt
  omega

theorem read_open {Q : Declared.Order} (wo : IsWellOrder R4Forest.Below (· < ·))
    (d : OpenDerivation Q) : ∃ L k, let P := R5KWorlds.run L k
      ∃ p v : P.Name, p < v ∧ v < P.node 0 0 ∧ E P (Z (bank L (k+9))) p v ∧
        Q.otp ≤ index (P.order wo) (P.node 0 0) := by
  obtain ⟨L,k,len,T,S,f,h⟩ := d
  let P := R5KWorlds.run L k
  letI := P.order wo
  have m : Moves P := moves (FairRun.fair _)
  obtain ⟨p,v,l,j,c⟩ := R5KTriple.seed (bank L (k+9))
  have paid := c (Z (bank L (k+9))) ⟨_,.nil⟩ (invisible_Z _) (cheaper_Z (Nat.lt_succ_self _))
  refine ⟨L,k,p,v,l,j,paid,?_⟩
  have r := rules (o := P.order wo) m len
  have t := closed (o := P.order wo) m f h
  exact (Arena.read r (increasing _) t (v := v) fun i => ⟨start l i,rfl,rfl,start_pay l i paid⟩).trans
    (Order.succ_le_iff.mpr (increasing _ j))

theorem larger : R4Forest.qb < BTBMS.seed 3 ∧ BTBMS.seed 3 < star := by decide +kernel

def inclusion : InitialSeg (α := R4Forest.Below) (· < ·) earlier where
  toFun x := ⟨⟨x.val,x.property.1⟩,x.property.2.trans (larger.1.trans larger.2)⟩
  inj' _ _ e := Subtype.ext (congrArg (fun y : Segment => y.val.val) e)
  map_rel_iff' := Iff.rfl
  mem_range_of_rel' a b l := ⟨⟨b.val.val,b.val.property,lt_trans l a.property.2⟩,rfl⟩

def q : Segment := ⟨⟨_,R4Forest.qb_std⟩,larger.1.trans larger.2⟩

def qBelow : PrincipalSeg (α := R4Forest.Below) (· < ·) earlier where
  toFun := inclusion
  inj' := inclusion.injective
  map_rel_iff' := inclusion.map_rel_iff
  top := q
  mem_range_iff_rel' := by
    intro x
    constructor
    · rintro ⟨y,rfl⟩; exact y.property.2
    intro l; exact ⟨⟨_,x.val.property,l⟩,rfl⟩

theorem viaOpen (a : Acc BTBMS.Std.lt tip) (c : R5KUpper.Compile OpenDerivation) :
    letI := localOrder a
    Bare.pto Schema.KNamed ≤ typein earlier q ∧ typein earlier q < rho a := by
  letI := localOrder a
  letI := inclusion.toRelEmbedding.isWellOrder
  refine ⟨?_,typein_lt_type _ _⟩
  exact (upper_of_open inclusion.toRelEmbedding.isWellOrder c).trans_eq (Ordinal.typein_top qBelow).symm

#print axioms noFixed
#print axioms read_open
#print axioms viaOpen
end R5KLowerGap.Ordinary
