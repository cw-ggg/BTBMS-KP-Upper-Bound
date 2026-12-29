import R5KNewBaseMobile
import R5KFairMobileSepConflict
import R5KFairEnlargeSeries
set_option autoImplicit false
noncomputable section
namespace R5KNewBase.Mobile
open Function R5KFairCompile R5KLogic R5KLowerGap
open OmegaY.PTO.Gap.Reduct hiding base
open R5KLowerRestart.FairRun (graph)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic
open R5KFairMobile (U base extra Link Aligns link cut)
open R5KFairMobileSep (sentence matrix bounded_row fresh)

variable {x y z : U} {σ : ℕ → U} {w : World} {o : OrderD} {ρ : Valuation}
  {k L : ℕ} {p : Formula} {τ : ℕ → Obj}

theorem base_double {i j : ℕ} (h : Graph.Double V z (base i) (base j)) :
    ∃ a, z = base a ∧ Graph.Double R5KNewBase.V a i j := by
  obtain ⟨a,d⟩ := R5KNewBase.pair i j
  refine ⟨a,ext (fun t => (h t).trans ?_),d⟩
  rcases t with n|n
  · simpa only [base,Sum.inl.injEq] using
      (show Mem V (base n) (base a) ↔ n = i ∨ n = j from d n).symm
  exact iff_of_false (by simp [base]) id

theorem box (a b : ℕ) : ∃ c, ∀ p x y, Mem V x (base a) → Mem V y (base b) →
    Graph.Pair V p x y → Mem V p (base c) := by
  obtain ⟨u,e⟩ := term a; obtain ⟨v,g⟩ := term b
  refine ⟨code (.rect u v),?_⟩
  rintro p (x|x) (y|y) hx hy ⟨s,t,j,k,l⟩ <;> try exact hx.elim
  · obtain ⟨i,rfl,d⟩ := base_double j
    obtain ⟨m,rfl,r⟩ := base_double k
    obtain ⟨n,rfl,q⟩ := base_double l
    have z := R5KNewBase.pair_iff.mp (show Graph.Pair R5KNewBase.V n x y from ⟨i,m,d,r,q⟩)
    change dec n ∈ dec (code _); rw [dec_code,z]
    change _ ∈ rectangle (val u) (val v); rw [e,g,rectangle,ZFSet.mem_range]
    exact ⟨(⟨dec x,hx⟩,⟨dec y,hy⟩),rfl⟩
  exact hy.elim

/-- No assumption on the carrier at slot 1, including all moving cuts. -/
theorem row (a b : ℕ) (u : σ 3 = base a) (v : σ 4 = base b) : Real σ sentence := by
  obtain ⟨c,d⟩ := box a b
  apply separate bounded_row fresh σ c
  intro p h t
  obtain ⟨x,hx,y,hy,j,_⟩ := (R5KFairMobileSep.read σ ⟨_,h⟩ p).mp t
  rw [u] at hx; rw [v] at hy; exact d p x y hx hy j

theorem no_series (a : U) (n y : ℕ → U) :
    ¬R5KFairMobileSep.Series V a (base 0) (base 1) n y := by
  intro r
  let s (i : ℕ) : U := if i = 1 then a else if i = 4 then base 1 else
    if i = 5 then n 0 else if i = 6 then n 1 else base 0
  have h := row (σ := s) 0 1 rfl rfl
  rw [Real,R5KFairMobileSep.sentence,Source.sep_real fresh,real_select fresh] at h
  obtain ⟨f,h⟩ := h
  apply test f; apply r.forces
  intro p; rw [h,R5KFairMobileSep.read s (show ∃ z, Mem V z (s 1) from
    ⟨_,(r.row 0).choose_spec.1⟩)]
  rfl

def Lower (x : Obj) := ∃ i, R5KFairMobile.decode x = .inl i

def Respond (o : OrderD) (ρ : Valuation) (w : World) (L k : ℕ) (τ : ℕ → Obj) (p : Formula) :=
  ∃ v f, Step o ρ w v L k f ∧ Yes body o ρ v (tr (shift f ∘ τ) true p) ∧
    ¬No body o ρ v (tr (shift f ∘ τ) true p)

theorem respond (src : Source.Base p) (l : Lose o ρ w) (pay : Pay w (bank L (k+1)))
    (av : ∀ i, Avail w (τ i)) (d : size p ≤ L) (b : size p < k)
    (slots : List ℕ) (lo : ∀ i ∈ slots, Lower (τ i))
    (valid : ∀ σ, (∀ i ∈ slots, ∃ j, σ i = base j) → Real σ p) :
    Respond o ρ w L k τ p := by
  let A := tr id true p
  obtain ⟨σ,s,r,h⟩ := link w (slots ++ A.params) τ av k
  have j : Link k w A.params σ τ := ⟨s,r,fun i m => h i (List.mem_append_right _ m)⟩
  have t : N.Holds V σ A := by
    rw [tr_real (R5KFairRegular.matrix src) _ _ (fun _ _ => False),comp_id]
    apply valid; intro i m
    obtain ⟨n,e⟩ := lo i m
    have a := h i (List.mem_append_left _ m); rw [e] at a
    generalize σ i = x at a ⊢; cases x
    · exact ⟨_,rfl⟩
    exact a.elim
  obtain ⟨v,f,u,y⟩ := decideN body l pay (A := A.map τ) (by rw [N.depth_map]; exact d)
  rw [N.map_map] at y
  have n := closed (fun i => available u.toKeep (av i)) (j.move u.toKeep) t u.lose u.paid d b
  refine ⟨v,f,u,?_⟩
  have hy := And.intro (y.resolve_right n) n
  simp only [A,tr_map,comp_id] at hy
  exact hy

theorem row_paid (l : Lose o ρ w) (pay : Pay w (bank L (k+1))) (av : ∀ i, Avail w (τ i))
    (d : size sentence ≤ L) (b : size sentence < k) (u : Lower (τ 3)) (v : Lower (τ 4)) :
    Respond o ρ w L k τ sentence := by
  apply respond R5KFairMobileSep.source l pay av d b [3,4]
  · simp; exact ⟨u,v⟩
  intro σ h
  obtain ⟨i,e⟩ := h 3 (by simp); obtain ⟨j,g⟩ := h 4 (by simp)
  exact row i j e g

theorem sep_paid (m : Matrix true p) (fr : ¬p.free false 2) (l : Lose o ρ w)
    (pay : Pay w (bank L (k+1))) (av : ∀ i, Avail w (τ i))
    (d : size (.ex 2 (Source.sep p)) ≤ L) (b : size (.ex 2 (Source.sep p)) < k) (u : Lower (τ 1)) :
    Respond o ρ w L k τ (.ex 2 (Source.sep p)) := by
  apply respond (.separate m fr) l pay av d b [1]
  · simpa using u
  intro σ h
  obtain ⟨i,e⟩ := h 1 (by simp)
  apply separate m fr σ i; rw [e]; exact fun _ t _ => t

theorem pair_paid (l : Lose o ρ w) (pay : Pay w (bank L (k+1))) (av : ∀ i, Avail w (τ i))
    (d : size (.ex 2 Small.pairing.form) ≤ L) (b : size (.ex 2 Small.pairing.form) < k)
    (u : Lower (τ 0)) (v : Lower (τ 1)) : Respond o ρ w L k τ (.ex 2 Small.pairing.form) := by
  apply respond .pair l pay av d b [0,1]
  · simp; exact ⟨u,v⟩
  intro σ h
  obtain ⟨i,e⟩ := h 0 (by simp); obtain ⟨j,g⟩ := h 1 (by simp)
  obtain ⟨z,t⟩ := R5KNewBase.pair i j
  refine ⟨base z,?_⟩
  simp (disch := decide) only [Small.spec,update_self,update_of_ne,e,g]
  rintro (n|n)
  · simpa only [base,Sum.inl.injEq] using (show Mem V (base n) (base z) ↔ n = i ∨ n = j from t n)
  exact iff_of_false id (by simp [base])

theorem collect_paid (l : Lose o ρ w) (pay : Pay w (bank L 15))
    (av : ∀ i, Avail w (τ i)) (d : size (Schema.collect p) ≤ L) (fr : ¬p.free false 3) :
    Respond o ρ w L 14 τ (Schema.collect p) := by
  obtain ⟨_,_,t,a⟩ := decideN body l pay (A := tr τ true (Schema.collect p))
    (by rwa [R5KFairMobile.depth_tr])
  rw [tr_map] at a
  have j := R5KFairMobile.collect body_low body_full t.lose t.paid d fr
    (fun i => available t.toKeep (av i))
  exact ⟨_,_,t,a.resolve_right j,j⟩

open R5KFairMobileSep (assignment)
open R5KLowerRestart.FairRun (X)

def Aligned (τ : ℕ → Obj) :=
  τ 3 = atom 0 ∧ τ 4 = atom 1 ∧
  τ 5 = R5KFairMobile.out base (num 0) ∧ τ 6 = R5KFairMobile.out base (num 1)

theorem aligned (f g : X → X) (x : Obj) : Aligned (shift g ∘ shift f ∘ assignment x) := by
  have a : R5KFairMobile.out base 0 = atom 0 := by
    unfold R5KFairMobile.out
    rw [show base 0 = R5KFairMobile.index 0 from R5KFairMobile.index_zero.symm,
        Equiv.symm_apply_apply]
  have b : R5KFairMobile.out base 1 = atom 1 := by
    unfold R5KFairMobile.out
    rw [show base 1 = R5KFairMobile.index 1 from R5KFairMobile.index_one.symm,
        Equiv.symm_apply_apply]
  unfold Aligned; rw [← same_zero,← same_one]; exact ⟨a,b,rfl,rfl⟩

def Contrast (o : OrderD) (ρ : Valuation) (L k : ℕ) (w : World) (τ : ℕ → Obj) :=
  Lose o ρ w ∧ Pay w (bank L k) ∧ (∀ i, Avail w (τ i)) ∧
  (∃ c ∈ w.S, τ 1 = cut c) ∧ Aligned τ ∧
  No R5KFairMobile.body o ρ w (tr τ true sentence) ∧
  Trace R5KFairMobile.body o ρ L k w (tr τ true sentence) ∧
  Yes body o ρ w (tr τ true sentence) ∧ ¬No body o ρ w (tr τ true sentence) ∧
  (∀ x, Avail w x → ¬Yes body o ρ w
    (tr (update (seed (atom 0) (atom 1)) 2 x) true Small.surjection.form)) ∧
  (∀ p, size (Schema.collect p) ≤ L → ¬p.free false 3 → ∀ ξ, (∀ j, Avail w (ξ j)) →
    ¬No body o ρ w (tr ξ true (Schema.collect p)) ∧ Respond o ρ w L 14 ξ (Schema.collect p))

theorem contrast (l : Lose o ρ w) (pay : Pay w (bank L (k+2))) (d : size sentence ≤ L)
    (testSize : size Small.surjection.form ≤ L) (b : L < k) (bk : 15 ≤ k) :
    ∃ c ∈ w.S, ∃ u v f g, Step o ρ w u L (k+1) f ∧ Step o ρ u v L k g ∧
      Contrast o ρ L k v (shift g ∘ shift f ∘ assignment (cut c)) := by
  obtain ⟨c,m,u,f,t,n,_⟩ := R5KFairMobileSep.pivot l pay d (by omega)
  have av : Avail w (cut c) := by simpa [Avail,cut] using m
  have ax (i) := available t.toKeep (R5KFairMobileSep.available_args av i)
  have lo (j : ℕ) : Lower (shift f (R5KFairMobile.out base j)) := by
    change Lower (R5KFairMobile.out base j)
    simp [Lower,R5KFairMobile.out,atom,R5KFairMobile.decode,R5KFairMobile.embed,base]
  obtain ⟨v,g,s,h,q⟩ := row_paid t.lose t.paid ax d (d.trans_lt b) (lo 0) (lo 1)
  let τ := shift g ∘ shift f ∘ assignment (cut c)
  have ready (i) : Avail v (τ i) := available s.toKeep (ax i)
  have old : No R5KFairMobile.body o ρ v (tr τ true sentence) := R5KFairMobile.carry n s d
  refine ⟨c,m,u,v,f,g,t,s,s.lose,s.paid,ready,⟨g (f c),?_,rfl⟩,aligned _ _ _,old,?_,h,q,?_,?_⟩
  · exact s.mem (whole (t.mem (whole m)))
  · have e : (tr id true sentence).map τ = tr τ true sentence := by rw [tr_map,comp_id]
    rw [← e] at old ⊢; exact track _ s.lose s.paid d (d.trans_lt b) ready old
  · exact fun _ a => test_closed a s.lose s.paid testSize (testSize.trans_lt b)
  intro p dp fr ξ a
  exact ⟨R5KFairMobile.collect body_low body_full s.lose (s.paid.lower (by unfold bank; omega)) dp fr a,
    collect_paid s.lose (s.paid.lower (by unfold bank; omega)) a dp fr⟩

theorem concrete (o : OrderD) (L : ℕ) (d : size sentence ≤ L)
    (ts : size Small.surjection.form ≤ L) : ∃ ρ v ξ, Contrast o ρ L (L+15) v ξ := by
  obtain ⟨x,v,l,_,j⟩ := graph.pair (bank L (L+15+2))
  let w : World := ⟨v,{x.val},by simpa using (show x.val < v.val from l),{0},0⟩
  let ρ : Valuation := fun _ => Order.succ (Inc o v)
  have loss : Lose o ρ w := fun _ _ => Order.lt_succ _
  have pay : Pay w (bank L (L+15+2)) := ⟨_,Finset.mem_singleton_self _,j⟩
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := contrast loss pay d ts (by omega) (by omega)
  exact ⟨_,_,_,h⟩

theorem no_copy (a : U) (e : ℕ → U) (z : e 0 = base 0) (t : e 1 = base 1) :
    ¬R5KFairMobileSep.Copy V a e := by
  intro h; have r := h.series; rw [z,t] at r
  exact no_series _ _ _ r
end R5KNewBase.Mobile

namespace R5KNewBase
open Function R5KFairCompile R5KLogic R5KLowerGap
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

theorem source {p : Formula} (src : Source.Base p) (σ : ℕ → ℕ) : Real σ p := by
  cases src with
  | ext => exact (Small.spec Small.extension).mpr fun g => ext g
  | pair =>
    obtain ⟨z,t⟩ := pair (σ 0) (σ 1)
    exact ⟨z,by simpa [Small.spec] using t⟩
  | union => obtain ⟨z,e⟩ := union_set (σ 0); exact ⟨z,by simpa [Small.spec] using e⟩
  | separate m f => exact separate m f σ
  | induction m f =>
    rw [Real,Schema.foundation_real m f]; exact fun step x => wf.induction x step
  | collect m f => exact collected m f σ

open R5KFairEnlarge.Series (Blocks Forms)

theorem no_blocks (n y : ℕ → ℕ) : ¬Blocks V 0 1 n y := by
  intro b
  have h : Forms V := ⟨source .pair,source .union,source R5KFairEnlarge.Series.cut_source⟩
  obtain ⟨f,t⟩ := h.force b (source R5KFairEnlarge.Series.source _)
  exact no_test f t

namespace Mobile
open R5KFairMobile (U base)

theorem no_blocks (n y : ℕ → U) : ¬Blocks V (R5KFairMobile.base 0) (R5KFairMobile.base 1) n y := by
  intro b
  have down {i : ℕ} {x : U} (m : Mem V x (R5KFairMobile.base i)) : ∃ j, R5KFairMobile.base j = x := by
    rcases x with a|a; exact ⟨a,rfl⟩; exact m.elim
  choose a e using fun i => down ((b.low _).mpr ⟨i,rfl⟩)
  choose c r using fun i => down ((b.high _).mpr (.inr ⟨i,rfl⟩))
  have j : Injective R5KFairMobile.base := fun _ _ h => Sum.inl.inj h
  apply R5KNewBase.no_blocks a c
  refine ⟨fun h => R5KNewBase.ext h,fun i k q => b.inj (by rw [← e,← e,q]),?_,?_,?_,
    j ((r 0).trans b.start),?_,?_,numbers⟩
  · intro x i; have t := b.mem (R5KFairMobile.base x) i
    simp only [← e,j.eq_iff] at t; exact t
  · intro x; have t := b.low (R5KFairMobile.base x)
    simp only [← e,j.eq_iff] at t; exact t
  · intro x; have t := b.high (R5KFairMobile.base x)
    simp only [← r,j.eq_iff] at t; exact t
  · intro i x; have t := b.succ i (R5KFairMobile.base x)
    simp only [← r,j.eq_iff] at t; exact t
  intro x t
  have s := absolute (Small.numberSet (by decide : 0 < 1)).mat (fun _ => x)
  simp only [Real,R5KNewBase.Real,Small.spec,comp_apply] at s
  exact j (b.unique _ (s.mpr t))
end Mobile
end R5KNewBase
