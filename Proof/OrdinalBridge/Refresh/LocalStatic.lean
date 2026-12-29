import OrdinalBridge.FairSeed
import OneYTruth.OmegaPTO.ZeroReflect
import TBMS.PTO.Interval

/-! Local static levels in an arbitrary one-layer pair. No transitivity
assumption is made on the pair. The finite set of roots is chosen afresh
for each reflection, with the same interval and the same path relations. -/
set_option autoImplicit false
namespace OrdinalBridge.LocalStatic
open OmegaY.PTO OneY.PairPTO Ordinal Relation
open TBMS.PTO.Interval (Piece)
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] (P : Pair 1 ((· < ·) : X → X → Prop))
  {t x y : X} {L : ℕ → ℕ → Prop}

def edge (t y a : X) (u v : Piece t y) := P.rel 0 a u.val v.val

/-- A finite ordered list of roots becomes a genuine zero-key model on `(t,y]`.
The last root `t` ensures that all reflected points stay above the threshold. -/
def finiteModel (tx : t < x) (xy : x < y) (rel : P.rel 0 t x y)
    {r : ℕ} (h : Fin r → X) (inc : StrictMono h) (bd : ∀ i, h i ≤ t)
    (last : ∃ i, h i = t) : Bands 0 r (Piece t y) where
  R j _ u v := ∃ l : j < r, edge P t y (h ⟨j,l⟩) u v
  p := ⟨x,tx,xy.le⟩
  E := ⟨y,tx.trans xy,le_rfl⟩
  lt := xy
  valid := by
    rintro i q u v ⟨l,p⟩
    exact ⟨l,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,(P.shape p).2.2⟩
  weaken := fun a _ _ => a
  initial := by
    intro i l
    refine ⟨l,?_⟩
    change P.rel 0 (h ⟨i,l⟩) x y
    rcases (bd ⟨i,l⟩).eq_or_lt with e|e
    · rwa [e]
    exact P.weaken e rel
  reflect := by
    rintro n f c i q u fs b ⟨l,ctrl⟩
    let d := Fin.append h (Subtype.val ∘ f)
    let k := Fin.natAdd r c
    have ds : StrictMono d := append_strict inc (fun _ _ a => fs a)
      (fun i j => (bd i).trans_lt (f j).property.1)
    have da (a : Fin r) : d (a.castAdd n) = h a := Fin.append_left _ _ _
    have db (a : Fin n) : d (Fin.natAdd r a) = (f a).val := Fin.append_right _ _ _
    have small (a) : d a < u.val := by
      cases a using Fin.addCases with
      | left a => rw [da]; exact (bd a).trans_lt u.property.1
      | right a => rw [db]; exact b a
    have pay : P.rel 0 (h ⟨i,l⟩) (d k) u.val := by rw [show d k = _ from db c];exact ctrl
    obtain ⟨g,m,lo,fix,keep,top⟩ := Unary.complete P d k ds small pay
    have frozen (a : Fin r) : g (a.castAdd n) = h a :=
      (fix _ (show a.val < r+c.val by omega)).trans (da a)
    change ∀ a, g a < d (Fin.natAdd r c) at lo
    rw [db] at lo
    obtain ⟨i₀,e₀⟩ := last
    have lower (a : Fin n) : t < g (Fin.natAdd r a) :=
      ((frozen i₀).trans e₀).symm.trans_lt (m (show i₀.val < r+a.val by omega))
    let v (a : Fin n) : Piece t y := ⟨_,lower a,(lo _).le.trans (f c).property.2⟩
    refine ⟨v,fun _ _ a => m (Nat.add_lt_add_left a r),fun _ => lo _,?_,?_,?_⟩
    · intro a ac
      exact Subtype.ext ((fix _ (Nat.add_lt_add_left ac r)).trans (db a))
    · rintro j _ a z ⟨jl,p⟩
      refine ⟨jl,?_⟩
      have s := keep 0 (Fin.castAdd n ⟨j,jl⟩) (Fin.natAdd r a) (Fin.natAdd r z)
      rw [da,db,db,frozen] at s
      exact s p
    · rintro j w a earlier ⟨jl,p⟩
      have ji : j < i := by
        rcases earlier with e|⟨_,e⟩
        · exact e
        exact (e.ne (Subsingleton.elim _ _)).elim
      refine ⟨jl,?_⟩
      have s := top 0 (Fin.castAdd n ⟨j,jl⟩) (Fin.natAdd r a)
      rw [da,db,frozen,show d k = _ from db c] at s
      exact s (.inr ⟨rfl,inc (show (⟨j,jl⟩ : Fin r) < ⟨i,l⟩ from ji)⟩) p

/-- Restrict a request to its finite root support before closing under paths. -/
def freeze (tx : t < x) (xy : x < y) (rel : P.rel 0 t x y)
    (h : ℕ → X) (inc : ∀ ⦃i j⦄, L i j → h i < h j) (gap : ∀ i, h i < t) :
    TBMS.PTO.Static L ((· < ·) : Piece t y → Piece t y → Prop) where
  edge i := TransGen (edge P t y (h i))
  p := ⟨x,tx,xy.le⟩
  E := ⟨y,tx.trans xy,le_rfl⟩
  lt := xy
  valid := by
    intro i a b e
    induction e with
    | single e => exact (P.shape e).2.2
    | tail _ e ih => exact lt_trans ih (show _ < _ from (P.shape e).2.2)
  weaken := fun a b => TransGen.mono (fun _ _ p => P.weaken (inc b) p) _ _ a
  trans := fun a b => a.trans b
  initial := fun i => .single (P.weaken (gap i) rel)
  reflect := by
    intro n f c θ u qs m b e
    let S := insert t ((insert θ qs).image h)
    let E := S.orderIsoOfFin rfl
    let d (i : Fin S.card) := (E i).val
    have ds : StrictMono d := fun _ _ l => E.strictMono l
    have bd (i) : d i ≤ t := by
      rcases Finset.mem_insert.mp (E i).property with a|a
      · exact a.le
      obtain ⟨j,_,p⟩ := Finset.mem_image.mp a
      exact (p.symm.trans_lt (gap _)).le
    have last : ∃ i, d i = t := ⟨E.symm ⟨t,Finset.mem_insert_self ..⟩,
      congrArg Subtype.val (E.apply_symm_apply _)⟩
    let V := finiteModel P tx xy rel d ds bd last
    have indexed (i) (l : i ∈ insert θ qs) : ∃ j : Fin S.card, d j = h i :=
      ⟨E.symm ⟨h i,Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ l)⟩,
        congrArg Subtype.val (E.apply_symm_apply _)⟩
    have eq {i} {j : Fin S.card} (a : d j = h i) :
        Zero.Trail V j.val = TransGen (edge P t y (h i)) := by
      apply congrArg TransGen
      rw [← a]
      funext v w
      exact propext ⟨fun ⟨_,p⟩ => p,fun p => ⟨j.isLt,p⟩⟩
    obtain ⟨j,hj⟩ := indexed θ (Finset.mem_insert_self ..)
    rw [← eq hj] at e
    have fs : StrictMono f := fun _ _ => m _ _
    obtain ⟨g,s,r,a,p,z⟩ := Zero.reflect_path e fs b
    refine ⟨g,fun _ _ l => s l,r,fun i l => a i (fs l),?_,?_⟩
    · intro i l v w
      obtain ⟨k,hk⟩ := indexed i (Finset.mem_insert_of_mem l)
      rw [← eq hk]
      exact p _ _ _
    · intro i l u' v
      obtain ⟨k,hk⟩ := indexed i (Finset.mem_insert_of_mem l)
      rw [← eq hk]
      exact z _ _ (ds.lt_iff_lt.mp (hk.trans_lt ((inc u').trans_eq hj.symm)))

#print axioms finiteModel
#print axioms freeze
end
end OrdinalBridge.LocalStatic
