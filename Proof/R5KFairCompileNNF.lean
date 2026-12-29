import R5KFairCompileArena

/-! Local NNF moves. A chosen instance must already be available. A new
witness to the failure of a universal need only be available afterwards. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairCompile
open R5KLowerGap R5KLowerRestart.FairRun R5KLogic Tag
variable {w v : World} {o : OrderD} {ρ : Valuation} {B : Body} {L k q : ℕ}
  {f : X → X} {A C : N Obj} {P : N (Option Obj)} {x y : Obj}

abbrev Step (o : OrderD) (ρ : Valuation) (w v : World) (L k : ℕ) (f : X → X) :=
  Down o ρ w v (bank L (k+1)) (bank L k) f
abbrev Yes (B : Body) (o : OrderD) (ρ : Valuation) (w : World) (A : N Obj) := H B o ρ w (src A)
abbrev No (B : Body) (o : OrderD) (ρ : Valuation) (w : World) (A : N Obj) := Yes B o ρ w A.dual

theorem available (p : Keep w v q f) (h : Avail w x) : Avail v (shift f x) := by
  intro y m
  obtain ⟨z,j,rfl⟩ := List.mem_map.mp m
  exact p.mem (whole (h _ j))

theorem faithful (p : Keep w v q f) (hx : Avail w x) (hy : Avail w y)
    (e : shift f x = shift f y) : x = y := by
  have m : StrictMonoOn f (↑w.S : Set X) := fun _ h _ j => p.mono (whole h) (whole j)
  letI : Nonempty X := ⟨b⟩
  let g := Function.invFunOn f (↑w.S : Set X)
  have fixed {a : Obj} (h : Avail w a) : shift g (shift f a) = a := by
    unfold shift
    simp only [List.map_map]
    have eq : a.2.map (g ∘ f) = a.2.map id :=
      List.map_congr_left fun i j => m.injOn.leftInvOn_invFunOn (h i j)
    rw [eq,List.map_id]
  exact (fixed hx).symm.trans ((congrArg (shift g) e).trans (fixed hy))

theorem equality (l : Lose o ρ w) (hx : Avail w x) (hy : Avail w y)
    (h : Yes B o ρ w (.atom true true x y)) : x = y := by
  obtain ⟨_,_,p,_,_,d⟩ := expose l h
  exact faithful p hx hy d

theorem noRefl (l : Lose o ρ w) (p : Pay w (bank L (k+1)))
    (h : No B o ρ w (.atom true true x x)) : False := by
  obtain ⟨_,_,_,no⟩ := fail (B := B) (t := src (.atom true true x x)) l p
    (Nat.lt_succ_self (bank L k)) (by change 2*0+2 < bank L k; unfold bank; omega) h
  exact no rfl

theorem decideN (B : Body) (l : Lose o ρ w) (p : Pay w (bank L (k+1))) (d : A.depth ≤ L) :
    ∃ v f, Step o ρ w v L k f ∧
      (Yes B o ρ v (A.map (shift f)) ∨ No B o ρ v (A.map (shift f))) := by
  obtain ⟨v,f,r,h⟩ := chooseTag (B := B) (t := src A) l p
    (Nat.lt_succ_self (bank L k)) (by change 2*A.depth+2 < bank L k; unfold bank; omega)
  rw [move_flip] at h
  exact ⟨v,f,r,h⟩

theorem splitAnd (l : Lose o ρ w) (p : Pay w (bank L (k+1))) (h : No B o ρ w (.bin true A C))
    (d : (N.bin true A C).depth ≤ L) : ∃ v f, Step o ρ w v L k f ∧
      (No B o ρ v (A.map (shift f)) ∨ No B o ρ v (C.map (shift f))) := by
  obtain ⟨v,f,r,no⟩ := fail (B := B) (t := src (.bin true A C)) l p
    (Nat.lt_succ_self (bank L k)) (by simp only [depth,bank]; omega) h
  refine ⟨v,f,r,?_⟩
  change ¬(¬No B o ρ v (A.map (shift f)) ∧ ¬No B o ρ v (C.map (shift f))) at no
  tauto

theorem splitForall (l : Lose o ρ w) (p : Pay w (bank L (k+1))) (h : No B o ρ w (.quant false P))
    (d : (N.quant false P).depth ≤ L) : ∃ v f, Step o ρ w v L k f ∧
      ∃ u, Avail v u ∧ No B o ρ v ((P.map (Option.map (shift f))).inst u) := by
  obtain ⟨v,f,r,no⟩ := fail (B := B) (t := src (.quant false P)) l p
    (Nat.lt_succ_self (bank L k)) (by simp only [depth,bank]; omega) h
  change ¬∀ u, Avail v u → ¬No B o ρ v ((P.map (Option.map (shift f))).inst u) at no
  push Not at no
  exact ⟨v,f,r,no⟩

theorem useOr {Z : N Obj} (l : Lose o ρ w) (p : Pay w (bank L (k+1)))
    (h : No B o ρ w (.bin false A C)) (d : (N.bin false A C).depth ≤ L) (alt : Z = A ∨ Z = C) :
    ∃ v f, Step o ρ w v L k f ∧ No B o ρ v (Z.map (shift f)) := by
  have lt : Z.depth < (N.bin false A C).depth := by
    rcases alt with rfl|rfl <;> rw [N.depth] <;> omega
  obtain ⟨v,f,k',pos|neg⟩ := decideN B l p (lt.le.trans d)
  · have g := H.carry (t := src (N.bin false A C).dual) h k'.toKeep
      (cheap (by simpa only [depth,N.depth_dual] using d) _)
    obtain ⟨u,j,r,_,_,test⟩ := expose k'.lose g
    have feeLt : fee (src (Z.map (shift f))) < fee (move f (src (N.bin false A C).dual)) := by
      rw [fee_move]; apply child; simpa only [depth,N.depth_map,N.depth_dual]
    have z := H.carry pos r feeLt
    simp only [move,duty.eq_def,N.map,N.dual,positive,Bool.not_false,if_true,N.map_dual,
      N.dual_dual,N.map_map,shift_comp] at test z
    rcases alt with rfl|rfl
    · exact (test.1 z).elim
    exact (test.2 z).elim
  exact ⟨v,f,k',neg⟩

theorem useEx (l : Lose o ρ w) (p : Pay w (bank L (k+1))) (h : No B o ρ w (.quant true P))
    (d : (N.quant true P).depth ≤ L) (hx : Avail w x) :
    ∃ v f, Step o ρ w v L k f ∧ No B o ρ v ((P.inst x).map (shift f)) := by
  have lt : (P.inst x).depth < (N.quant true P).depth := by simp [N.inst,N.depth]
  obtain ⟨v,f,k',pos|neg⟩ := decideN B l p (lt.le.trans d)
  · have g := H.carry (t := src (N.quant true P).dual) h k'.toKeep
      (cheap (by simpa only [depth,N.depth_dual] using d) _)
    obtain ⟨u,j,r,_,_,test⟩ := expose k'.lose g
    have feeLt : fee (src ((P.inst x).map (shift f))) < fee (move f (src (N.quant true P).dual)) := by
      rw [fee_move]; apply child; simpa only [depth,N.depth_map,N.depth_dual]
    have z := H.carry pos r feeLt
    have t := test _ (available r (available k'.toKeep hx))
    simp only [move,N.map_map,map_inst,Option.map_comp_map,shift_comp,← Function.comp_apply (f := shift j) (g := shift f)] at z
    simp only [N.inst,N.map_map] at z
    change ¬H B o ρ u (src ((((P.dual.map (Option.map (shift f))).map (Option.map (shift j))).inst
      (shift j (shift f x))).dual)) at t
    simp only [N.map_map,Option.map_comp_map,shift_comp,N.map_dual,N.inst,N.dual_dual,
      ← Function.comp_apply (f := shift j) (g := shift f)] at t
    exact (t z).elim
  exact ⟨v,f,k',neg⟩
end R5KFairCompile
