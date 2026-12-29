import R5KFairEscape

/-! A fixed price for every finite list of decisions. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSelect
open R5KFairEscape R5KFairSimultaneous R5KFairAudit R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Function
open R5KLowerRestart.FairRun (X)
variable {w v u : World} {o : OrderD} {ρ : Valuation} {q n k L m i : ℕ} {f g : X → X}
  {B : Body} {Q : Declared.Order} {A C : N Obj} {P : N (Option Obj)} {x : Obj}

def Funds (w : World) (q n : ℕ) := Cash w (List.replicate (n+1) q)

theorem Funds.pay (h : Funds w q n) : Pay w q := by
  rw [Funds,List.replicate_succ] at h
  obtain ⟨x,j,_,e,_⟩ := h
  exact ⟨x,j.1,e⟩

theorem Funds.lower (h : Funds w q n) (l : k ≤ n) : Funds w q k := by
  have aux {y : X} {a b : ℕ} (t : Stack w y (List.replicate b q)) (j : a ≤ b) :
      Stack w y (List.replicate a q) := by
    induction a generalizing b y with
    | zero => trivial
    | succ a ih =>
      cases b with
      | zero => omega
      | succ b =>
        rw [List.replicate_succ] at t ⊢
        obtain ⟨x,m,p,e,r⟩ := t
        exact ⟨x,m,p,e,ih r (by omega)⟩
  exact aux h (Nat.succ_le_succ l)

abbrev Pass (o : OrderD) (ρ : Valuation) (w v : World) (q : ℕ) (f : X → X) := Down o ρ w v q q f

theorem same (l : Lose o ρ w) (p : Pay w q) : Pass o ρ w w q id := ⟨stay ..,l,p⟩

theorem join (a : Pass o ρ w v q f) (b : Pass o ρ v u q g) : Pass o ρ w u q (g ∘ f) :=
  ⟨chain a.toKeep b.toKeep le_rfl,b.lose,b.paid⟩

theorem asStep (a : Pass o ρ w v q f) (h : bank L (k+1) ≤ q) : Step o ρ w v L k f :=
  ⟨reduceKeep a.toKeep h,a.lose,a.paid.lower (by unfold bank at *; omega)⟩

theorem load (l : Lose o ρ w) (p : Pay w (q+1)) (n : ℕ) :
    ∃ v f, Down o ρ w v (q+1) q f ∧ Funds v q n := by
  obtain ⟨x,j,e⟩ := p
  obtain ⟨u,f,a,h,d,b,r⟩ := reflect j e q
  have ed : Edge (q+1) u.d.val w.d.val := by rwa [d]
  obtain ⟨v,g,eq,y,paid⟩ := R5KFairCompile.replicate ed (d.trans_lt (w.below _ j))
    (Nat.lt_succ_self _) r (show Cash u [] from trivial) (n+1)
  rw [List.append_nil] at paid
  have t : Funds v q n := paid
  exact ⟨_,_,⟨chain a g le_rfl,l.down (eq.le.trans h.lt.le)
    (y.trans b),t.pay⟩,t⟩

theorem stock (l : Lose o ρ w) (p : Pay w (q+1)) (n : ℕ) :
    ∃ v f, Pass o ρ w v q f ∧ Funds v q n := by
  obtain ⟨v,f,h,c⟩ := load l p n
  exact ⟨v,f,⟨reduceKeep h.toKeep (Nat.le_succ _),h.lose,h.paid⟩,c⟩

theorem takeTag {t : Tag} (l : Lose o ρ w) (p : Funds w q (n+1)) (d : fee t + 1 < q) :
    ∃ v f, Pass o ρ w v q f ∧ Funds v q n ∧
      (H B o ρ v (move f t) ∨ ¬ duty B v (H B o ρ v) (move f t)) := by
  rw [Funds,List.replicate_succ] at p
  obtain ⟨v,f,h,c,r⟩ := spend (B := B) (t := t) l p d (Nat.lt_succ_self _)
  have u : Funds v q n := c
  exact ⟨_,_,⟨h.toKeep,h.lose,u.pay⟩,u,r⟩

theorem choose (B : Body) (l : Lose o ρ w) (p : Funds w q (n+1)) (d : 2*A.depth+3 < q) :
    ∃ v f, Pass o ρ w v q f ∧ Funds v q n ∧
      (Yes B o ρ v (A.map (shift f)) ∨ No B o ρ v (A.map (shift f))) := by
  have neg {t : Tag} (e : positive t = false) (b : 2*depth t+3 < q) :
      ∃ v f, Pass o ρ w v q f ∧ Funds v q n ∧
        (H B o ρ v (move f t) ∨ H B o ρ v (move f (flip t))) := by
    obtain ⟨v,f,h,c,r⟩ := takeTag (B := B) (t := t) l p (by simp [fee,e]; omega)
    simp only [duty,pos_move,e,Bool.false_eq_true,if_false,not_not,move_flip] at r ⊢
    exact ⟨_,_,h,c,r⟩
  cases a : positive (.src A) with
  | false =>
    obtain ⟨v,f,h,c,r⟩ := neg a d
    rw [move_flip] at r; exact ⟨_,_,h,c,r⟩
  | true =>
    obtain ⟨v,f,h,c,r⟩ := neg (t := flip (.src A)) (by simp [a]) (by rw [depth_flip]; exact d)
    rw [R5KFairCompile.flip_flip,move_flip] at r; exact ⟨_,_,h,c,r.symm⟩

theorem reject (l : Lose o ρ w) (p : Funds w q (n+1)) (d : 2*A.depth+3 < q)
    (no : No B o ρ w A) : ∃ v f, Pass o ρ w v q f ∧ Funds v q n ∧
      ¬ duty B v (H B o ρ v) (move f (.src A)) := by
  obtain ⟨v,f,h,c,r|r⟩ := takeTag (B := B) (t := .src A) l p
    (by unfold fee; change 2*A.depth + _ + 1 < q; split <;> omega)
  · have t := H.carry (t := flip (.src A)) no h.toKeep (by
      rw [fee,depth_flip]; change 2*A.depth + _ < q; split <;> omega)
    rw [move_flip] at t; exact (conflict h.lose r t).elim
  exact ⟨_,_,h,c,r⟩

theorem both (l : Lose o ρ w) (p : Funds w q (n+1)) (h : No B o ρ w (.bin true A C))
    (d : (N.bin true A C).depth ≤ L) (b : bank L 1 ≤ q) : ∃ v f, Pass o ρ w v q f ∧ Funds v q n ∧
      (No B o ρ v (A.map (shift f)) ∨ No B o ρ v (C.map (shift f))) := by
  obtain ⟨v,f,r,cash,no⟩ := reject l p (by unfold bank at b; omega) h
  refine ⟨v,f,r,cash,?_⟩
  change ¬(¬No B o ρ v (A.map (shift f)) ∧ ¬No B o ρ v (C.map (shift f))) at no
  tauto

theorem every (l : Lose o ρ w) (p : Funds w q (n+1)) (h : No B o ρ w (.quant false P))
    (d : (N.quant false P).depth ≤ L) (b : bank L 1 ≤ q) : ∃ v f, Pass o ρ w v q f ∧ Funds v q n ∧
      ∃ u, Avail v u ∧ No B o ρ v ((P.map (Option.map (shift f))).inst u) := by
  obtain ⟨v,f,r,cash,no⟩ := reject l p (by unfold bank at b; omega) h
  change ¬∀ u, Avail v u → ¬No B o ρ v ((P.map (Option.map (shift f))).inst u) at no
  push Not at no
  exact ⟨v,f,r,cash,no⟩

theorem takeOr {Z : N Obj} (l : Lose o ρ w) (p : Funds w q (n+1))
    (h : No B o ρ w (.bin false A C)) (d : (N.bin false A C).depth ≤ L) (alt : Z = A ∨ Z = C) (b : bank L 1 ≤ q) :
    ∃ v f, Pass o ρ w v q f ∧ Funds v q n ∧ No B o ρ v (Z.map (shift f)) := by
  have lt : Z.depth < (N.bin false A C).depth := by
    rcases alt with rfl|rfl <;> rw [N.depth] <;> omega
  obtain ⟨v,f,k',cash,pos|neg⟩ := choose B l p (A := Z) (by unfold bank at b; omega)
  · have g := H.carry (t := Tag.src (N.bin false A C).dual) h k'.toKeep
      ((cheap (by simpa only [depth,N.depth_dual] using d) 1).trans_le b)
    obtain ⟨u,j,r,_,_,test⟩ := expose k'.lose g
    have feeLt : fee (Tag.src (Z.map (shift f))) < fee (move f (Tag.src (N.bin false A C).dual)) := by
      rw [fee_move]; apply child; simpa only [depth,N.depth_map,N.depth_dual]
    have z := H.carry pos r feeLt
    simp only [move,duty.eq_def,N.map,N.dual,positive,Bool.not_false,if_true,N.map_dual,
      N.dual_dual,N.map_map,shift_comp] at test z
    rcases alt with rfl|rfl
    · exact (test.1 z).elim
    exact (test.2 z).elim
  exact ⟨v,f,k',cash,neg⟩

theorem takeEx (l : Lose o ρ w) (p : Funds w q (n+1)) (h : No B o ρ w (.quant true P))
    (d : (N.quant true P).depth ≤ L) (hx : Avail w x) (b : bank L 1 ≤ q) :
    ∃ v f, Pass o ρ w v q f ∧ Funds v q n ∧ No B o ρ v ((P.inst x).map (shift f)) := by
  have lt : (P.inst x).depth < (N.quant true P).depth := by simp [N.inst,N.depth]
  obtain ⟨v,f,k',cash,pos|neg⟩ := choose B l p (A := P.inst x) (by unfold bank at b; omega)
  · have g := H.carry (t := Tag.src (N.quant true P).dual) h k'.toKeep
      ((cheap (by simpa only [depth,N.depth_dual] using d) 1).trans_le b)
    obtain ⟨u,j,r,_,_,test⟩ := expose k'.lose g
    have feeLt : fee (Tag.src ((P.inst x).map (shift f))) < fee (move f (Tag.src (N.quant true P).dual)) := by
      rw [fee_move]; apply child; simpa only [depth,N.depth_map,N.depth_dual]
    have z := H.carry pos r feeLt
    have t := test _ (available r (available k'.toKeep hx))
    simp only [move,N.map_map,map_inst,Option.map_comp_map,shift_comp,← Function.comp_apply (f := shift j) (g := shift f)] at z
    simp only [N.inst,N.map_map] at z
    change ¬H B o ρ u (Tag.src ((((P.dual.map (Option.map (shift f))).map (Option.map (shift j))).inst
      (shift j (shift f x))).dual)) at t
    simp only [N.map_map,Option.map_comp_map,shift_comp,N.map_dual,N.inst,N.dual_dual,
      ← Function.comp_apply (f := shift j) (g := shift f)] at t
    exact (t z).elim
  exact ⟨v,f,k',cash,neg⟩
end R5KFairSelect
