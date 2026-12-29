import R5KFairMobileTree
import R5KFairSelect
import R5KFairEnlarge
set_option autoImplicit false
noncomputable section
namespace R5KFairMobileUnion
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile
open R5KLowerRestart.FairRun (X graph)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open R5KFairAudit R5KFairSimultaneous R5KFairSelect
variable {α : Type} {w v u : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {i L m k n q : ℕ} {f g : X → X} {x : X} {A : N α} {σ : α → U} {τ : α → Obj}
  {a c : α} {F : Set Formula} {Γ : List (N α)} {s : Site} {r : List Bool}

/-- Constant codes. -/
def code (σ : α → U) (j : α) := atom (index.symm (σ j))

theorem ready (w : World) (σ : α → U) (j : α) : Avail w (code σ j) := by intro _ h; cases h

theorem code_link (w : World) (σ : α → U) (l : List α) (n : ℕ) : Link n w l σ (code σ) := by
  classical
  let ptr : U → Point := Sum.elim (fun _ => Point.first) (fun i => ⟨⟨[]⟩,i⟩)
  let t := insert Point.first (l.map (ptr ∘ σ)).toFinset
  let b : Pairs := t.image fun p => (p,p)
  have e {p : Point} (h : p ∈ t) : p.key.names = [] := by
    rcases Finset.mem_insert.mp h with rfl|j; rfl
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp j)
    rw [comp_apply]; cases σ i <;> rfl
  refine ⟨b,⟨⟨?_,?_⟩,Finset.mem_image_of_mem (fun p => (p,p)) (Finset.mem_insert_self ..),?_,?_⟩,?_⟩
  · intro a j; obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp j; exact fun _ _ => rfl
  · intro a j b m; obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp j; obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp m; rfl
  · intro a j; obtain ⟨p,r,rfl⟩ := Finset.mem_image.mp j; exact e r
  · intro a j; obtain ⟨p,r,rfl⟩ := Finset.mem_image.mp j; change usable w p.key; simp [usable,e r]
  intro i m
  have h : ptr (σ i) ∈ t := Finset.mem_insert_of_mem (List.mem_toFinset.mpr
    (List.mem_map_of_mem (f := ptr ∘ σ) m))
  rw [code,atom,decode,Equiv.apply_symm_apply]
  generalize σ i = a at h ⊢; cases a
  · rfl
  exact Finset.mem_image_of_mem (fun p => (p,p)) h

theorem mobile_duty (l : Lose o ρ u) (p : Pay u (bank L (L+1))) (d : A.depth ≤ L)
    (h : N.Holds V σ A) : duty body u (H body o ρ u) (.src (A.map (code σ))) := by
  have neg := closed (ready u σ) (code_link u σ A.params (L+1)) h l p d (Nat.lt_succ_of_le d)
  cases A with
  | atom b e a c =>
    cases b
    · exact neg
    obtain ⟨_,board,al⟩ := code_link u σ [a,c] 0
    have eq := board.atomic (al a List.mem_cons_self) (al c (List.mem_cons_of_mem _ List.mem_cons_self))
    cases e
    · exact eq.2.mp h
    exact eq.1.mp h
  | bin b P T =>
    cases b
    · exact neg
    rw [N.depth] at d
    exact ⟨closed (ready u σ) (code_link ..) h.1 l p (by omega) (by omega),
      closed (ready u σ) (code_link ..) h.2 l p (by omega) (by omega)⟩
  | quant b P =>
    cases b
    · rw [N.depth] at d
      change ∀ z, Avail u z → ¬No body o ρ u ((P.map (Option.map (code σ))).inst z)
      intro z az
      obtain ⟨_,b,e⟩ := code_link u σ (N.quant false P).params (L+2)
      obtain ⟨y,t,sub,b',hy⟩ := b.back az
      have j : Link (L+1) u P.params (R5KLogic.extend σ y) (R5KLogic.extend (code σ) z) := by
        refine ⟨t,b',?_⟩
        rintro (_|a) mem
        · exact hy
        exact (e a ((N.mem_quant ..).mpr mem)).sub sub
      rw [← extend_inst]
      apply closed _ j (h y) l p (by omega) (by omega)
      rintro (_|a); exact az; exact ready u σ a
    exact neg

open R5KFairRegular (Columns)

theorem columns_duty (C : Columns) (l : Lose o ρ u) (p : Pay u (bank L (L+1))) (d : A.depth ≤ L)
    (a : R5KFairFamilies.Ready u τ) (h : N.Holds C.ambient τ A) :
    duty C.B u (H C.B o ρ u) (.src (A.map τ)) := by
  have neg := C.closed_all a h l p d (Nat.lt_succ_of_le d)
  cases A with
  | atom b e x y => cases b; exact neg; cases e <;> exact h
  | bin b P T =>
    cases b
    · exact neg
    rw [N.depth] at d
    exact ⟨C.closed_all a h.1 l p (by omega) (by omega), C.closed_all a h.2 l p (by omega) (by omega)⟩
  | quant b P =>
    cases b
    · rw [N.depth] at d
      change ∀ z, Avail u z → ¬No C.B o ρ u ((P.map (Option.map τ)).inst z)
      intro z az
      rw [← extend_inst]
      apply C.closed_all _ (h z) l p (by omega) (by omega)
      rintro (_|a'); exact az; exact a a'
    exact neg

structure Diagram (o : OrderD) (ρ : Valuation) (L : ℕ) (v : World) : Prop where
  mobile : ∀ {β : Type} (D : N β) (η : β → U), D.depth ≤ L → N.Holds V η D →
    Yes body o ρ v (D.map (code η))
  columns : ∀ (C : Columns) {β : Type} (D : N β) (η : β → ℕ), D.depth ≤ L →
    N.Holds C.ambient (atom ∘ η) D → Yes C.B o ρ v (D.map (atom ∘ η))

theorem install (a : Fresh w v q k f x) (r : bank L (L+1) ≤ k) : Diagram o ρ L v := by
  constructor
  · intro β D η d h
    have small := (cheap (t := .src (D.map (code η))) (by rw [depth,N.depth_map]; exact d) _).le.trans r
    refine holds.mpr ⟨x,a.memx,small.trans a.registered,lower a.edge small,?_⟩
    intro u g t l
    rw [R5KFairCompile.move,N.map_map,show shift g ∘ code η = code η from rfl]
    exact mobile_duty l ((a.follow t).2.lower r) d h
  intro C β D η d h
  have small := (cheap (t := .src (D.map (atom ∘ η))) (by rw [depth,N.depth_map]; exact d) _).le.trans r
  refine holds.mpr ⟨x,a.memx,small.trans a.registered,lower a.edge small,?_⟩
  intro u g t l
  rw [R5KFairCompile.move,N.map_map,show shift g ∘ atom ∘ η = atom ∘ η from rfl]
  exact columns_duty C l ((a.follow t).2.lower r) d (by intro _ _ m; cases m) h

theorem Diagram.move (j : Diagram o ρ L v) (t : Keep v u q g) (r : bank L 0 ≤ q) : Diagram o ρ L u := by
  constructor
  · intro β D η d h
    have a := H.carry (j.mobile D η d h) t ((cheap (by rw [depth,N.depth_map]; exact d) _).trans_le r)
    rw [R5KFairCompile.move,N.map_map] at a; exact a
  intro C β D η d h
  have a := H.carry (j.columns C D η d h) t ((cheap (by rw [depth,N.depth_map]; exact d) _).trans_le r)
  rw [R5KFairCompile.move,N.map_map] at a; exact a

theorem Diagram.negative (j : Diagram o ρ L v) (d : A.depth ≤ L) (h : ¬N.Holds V σ A) :
    No body o ρ v (A.map (code σ)) := by
  have z := j.mobile A.dual σ (by simpa using d) ((N.holds_dual ..).mpr h)
  rwa [N.map_dual] at z
end R5KFairMobileUnion
