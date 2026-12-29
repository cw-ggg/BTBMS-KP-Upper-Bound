import R5KFairCompileRoot

/-! Push all four exits to primitive equality and membership queries.
An existential challenge must answer *every* available old code. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairCompile
open R5KLowerGap R5KLowerRestart.FairRun R5KLogic Tag R5KWorlds
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic

noncomputable def Trace (B : Body) (o : OrderD) (ρ : Valuation) (L : ℕ) : ℕ → World → N Obj → Prop
  | 0, _, _ => False
  | _+1, _, .atom true true x y => x ≠ y
  | _+1, _, .atom false true x y => x = y
  | k+1, w, .atom true false x y => ∃ v f, Step o ρ w v L k f ∧ ¬B v (H B o ρ v) (shift f x) (shift f y)
  | _+1, w, .atom false false x y => ∃ v f, Keep w v 1 f ∧ v.A = w.A ∧ Lose o ρ v ∧
      B v (H B o ρ v) (shift f x) (shift f y)
  | k+1, w, .bin true A C => ∃ v f, Step o ρ w v L k f ∧ (Trace B o ρ L k v (A.map (shift f)) ∨
      Trace B o ρ L k v (C.map (shift f)))
  | k+1, w, .bin false A C => ∀ Z : N Obj, Z = A ∨ Z = C → ∃ v f, Step o ρ w v L k f ∧
      Trace B o ρ L k v (Z.map (shift f))
  | k+1, w, .quant true P => ∀ x, Avail w x → ∃ v f, Step o ρ w v L k f ∧
      Trace B o ρ L k v ((P.inst x).map (shift f))
  | k+1, w, .quant false P => ∃ v f u, Step o ρ w v L k f ∧ Avail v u ∧
      Trace B o ρ L k v ((P.map (Option.map (shift f))).inst u)

variable {α : Type} {w : World} {B : Body} {o : OrderD} {ρ : Valuation} {L k : ℕ}
  {σ : α → Obj}

theorem track (A : N α) (l : Lose o ρ w) (p : Pay w (bank L k)) (small : A.depth ≤ L)
    (len : A.depth < k) (ready : ∀ i, Avail w (σ i)) (n : No B o ρ w (A.map σ)) :
    Trace B o ρ L k w (A.map σ) := by
  induction A generalizing k w with
  | atom s eq x y =>
    obtain _|k := k
    · omega
    cases eq <;> cases s
    · obtain ⟨_,_,r,a,h,d⟩ := expose l n
      exact ⟨_,_,r,a,h,d⟩
    · obtain ⟨_,_,r,d⟩ := fail (B := B) (t := src (.atom true false (σ x) (σ y))) l p
        (Nat.lt_succ_self (bank L k)) (by change 2*0+2 < bank L k; unfold bank; omega) n
      exact ⟨_,_,r,d⟩
    · exact (equality (B := B) l (ready x) (ready y) n)
    rw [N.map,Trace]
    intro e
    rw [N.map,e] at n
    exact noRefl l p n
  | bin s A C ih jh =>
    obtain _|k := k
    · omega
    rw [N.map] at n ⊢
    have cap : (N.bin s (A.map σ) (C.map σ)).depth ≤ L := by simpa [N.depth] using small
    rw [N.depth] at small len
    cases s
    · rw [Trace]
      intro Z alt
      obtain ⟨v,f,h,t⟩ := useOr l p n cap alt
      refine ⟨v,f,h,?_⟩
      rcases alt with rfl|rfl <;> rw [N.map_map] at t ⊢
      · exact ih h.lose h.paid (by omega) (by omega) (fun i => available h.toKeep (ready i)) t
      exact jh h.lose h.paid (by omega) (by omega) (fun i => available h.toKeep (ready i)) t
    obtain ⟨v,f,h,t⟩ := splitAnd l p n cap
    refine ⟨_,_,h,?_⟩
    rw [N.map_map,N.map_map] at t ⊢
    exact t.imp (ih h.lose h.paid (by omega) (by omega) (fun i => available h.toKeep (ready i)))
      (jh h.lose h.paid (by omega) (by omega) (fun i => available h.toKeep (ready i)))
  | quant s P ih =>
    obtain _|k := k
    · omega
    rw [N.map] at n ⊢
    have cap : (N.quant s (P.map (Option.map σ))).depth ≤ L := by simpa [N.depth] using small
    rw [N.depth] at small len
    cases s
    · obtain ⟨v,f,h,u,a,t⟩ := splitForall l p n cap
      refine ⟨_,_,_,h,a,?_⟩
      rw [N.map_map,Option.map_comp_map,← extend_inst] at t ⊢
      refine ih h.lose h.paid (by omega) (by omega) ?_ t
      intro i; cases i with
      | none => exact a
      | some i => exact available h.toKeep (ready i)
    rw [Trace]
    intro u a
    obtain ⟨v,f,h,t⟩ := useEx l p n cap a
    refine ⟨v,f,h,?_⟩
    rw [← extend_inst,N.map_map] at t ⊢
    refine ih h.lose h.paid (by omega) (by omega) ?_ t
    intro i; cases i with
    | none => exact available h.toKeep a
    | some i => exact available h.toKeep (ready i)

inductive Origin (Q : Declared.Order) (F : Set Formula) (w : World) : N Obj → Prop where
  | source (p : Formula) : p ∈ F → Source.Base p → ∀ τ : ℕ → Obj, (∀ j, Avail w (τ j)) →
      Origin Q F w (tr τ true p)
  | good : Origin Q F w (tr (seed (atom 0) (atom 1)) true Small.good.form)
  | test (u : Obj) : Avail w u → Origin Q F w
      (tr (Function.update (seed (atom 0) (atom 1)) 2 u) false Small.surjection.form)
  | root (P : N (Option Bool)) (u : Obj) : goal Q = .quant true P → P.SmallN → Avail w u →
      Origin Q F w (P.dual.map (extend initial u))

def size (p : Formula) := (tr id true p).depth

theorem trackTr {p : Formula} {s : Bool} {τ : ℕ → Obj} (l : Lose o ρ w)
    (paid : Pay w (bank L (L+1))) (small : size p ≤ L) (ready : ∀ i, Avail w (τ i))
    (n : No B o ρ w (tr τ s p)) : Trace B o ρ L (L+1) w (tr τ s p) := by
  have e : (tr id s p).map τ = tr τ s p := by rw [tr_map,Function.comp_id]
  have d : (tr id s p).depth ≤ L := by
    cases s
    · simpa only [tr_dual,Bool.not_true] using (show (tr id true p).dual.depth ≤ L from
        (N.depth_dual _).trans_le small)
    exact small
  rw [← e] at n ⊢
  exact track _ l paid d (Nat.lt_succ_of_le d) ready n

def Atomic (B : Body) (o : OrderD) (Q : Declared.Order) (F : Set Formula) (L : ℕ) :=
  ∃ ρ i w A, Core B o ρ Q i L w ∧ Pay w (bank L (L+1)) ∧ Origin Q F w A ∧ Trace B o ρ L (L+1) w A

variable {F : Set Formula} {Q : Declared.Order} {m : ℕ}

theorem analyse (B : Body) (o : OrderD) (d : Tree F false true [goal Q]) (fin : F.Finite)
    (ht : d.height + 1 < m) (cuts : d.cuts < m) :
    graph.Script o Q ∨ ∃ L, width Q m ≤ L ∧ Atomic B o Q F L := by
  classical
  let L := width Q m + fin.toFinset.sup size + size Small.good.form + size Small.surjection.form
  have cap : width Q m ≤ L := by unfold L; omega
  rcases dichotomy B o (L+1) d ht cuts cap with h|⟨ρ,i,v,c,p,x⟩
  · exact .inl h
  right
  have a (j : ℕ) : Avail v (seed (atom 0) (atom 1) j) := by
    by_cases e : j = 1 <;> simp [seed,e,Avail,atom]
  rcases x with h|⟨P,u,eq,t,r,h,_⟩
  · cases h with
    | source q j base τ r n =>
      have sm : size q ≤ fin.toFinset.sup size := Finset.le_sup (f := size) (by simpa using j)
      exact ⟨L,cap,ρ,i,v,_,c,p,.source q j base τ r,trackTr c.lose p (by unfold L; omega) r n⟩
    | good n => exact ⟨L,cap,ρ,i,v,_,c,p,.good,trackTr c.lose p (by unfold L; omega) a n⟩
    | test u r h =>
      refine ⟨L,cap,ρ,i,v,_,c,p,.test u r,trackTr c.lose p (by unfold L; omega) ?_ ?_⟩
      · intro j; by_cases e : j = 2
        · simpa [e] using r
        rw [Function.update_of_ne e]; exact a _
      rwa [No,tr_dual]
  have sm : P.dual.depth ≤ L := by
    have k : (goal Q).depth ≤ L := by unfold width at cap; omega
    rw [eq,N.depth] at k; rw [N.depth_dual]; omega
  refine ⟨L,cap,ρ,i,v,_,c,p,.root P u eq t r,track _ c.lose p sm (Nat.lt_succ_of_le sm) ?_ ?_⟩
  · intro j; cases j with
    | none => exact r
    | some j => intro _ h; cases h
  rwa [No,N.map_dual,N.dual_dual]

#print axioms analyse
end R5KFairCompile
