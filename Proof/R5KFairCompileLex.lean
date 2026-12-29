import R5KFairCompileDescent

/-! Arbitrarily many finite lexicographic levels, on the same graph.
No declared relation needs to be decidable by the Lean kernel. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairCompile
open R5KLowerGap R5KLowerRestart.FairRun R5KWorlds Tag OmegaY.PTO.Gap

variable {s : List ℕ} {B : Body} {o : OrderD} {ρ : Valuation} {q r n j : ℕ}
  {Q : Declared.Order} {D : ℕ → Prop}

theorem Bad.extend (h : Bad B o ρ Q j (q::s)) (big : 13 ≤ q) (small : r < q) (n : ℕ) :
    Bad B o ρ Q j (List.replicate n r ++ s) := by
  obtain ⟨_,c,k⟩ := h
  obtain ⟨v,l,a,p⟩ := refill (B := B) c.lose k small n
  exact ⟨v,⟨l,c.len,p _ _ c.num (show 1 < q by omega),p _ _ c.bad (show 11 < q by omega)⟩,a⟩

theorem Bad.trim (h : Bad B o ρ Q j (List.replicate n q ++ s)) (big : 13 ≤ q) :
    Bad B o ρ Q j s := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append] at h
    exact ih (h.extend big (show 0 < q by omega) 0)

theorem earlierQ {i j k : ℕ} (l : Q.full.lt i j) (r : Q.full.lt j k) : Q.full.lt i k := by
  letI := Q.full.wo
  exact (Ordinal.typein_lt_typein _).mp
    (((Ordinal.typein_lt_typein _).mpr l).trans ((Ordinal.typein_lt_typein _).mpr r))

/-- An iterated partition into increasing natural-number blocks.
The zero-dimensional pieces contain no comparable pair. -/
inductive Levels (Q : Declared.Order) : ℕ → (ℕ → Prop) → Prop where
  | zero {D : ℕ → Prop} : (∀ x y, D x → D y → ¬Q.full.lt y x) → Levels Q 0 D
  | next {n : ℕ} {D : ℕ → Prop} (u : ℕ → ℕ) : (∀ x y, D x → D y → Q.full.lt y x → u y ≤ u x) →
      (∀ k, Levels Q n (fun y => D y ∧ u y = k)) → Levels Q (n+1) D

theorem escape (h : Levels Q n D) (inD : D j) (bad : Bad B o ρ Q j ((15+n)::s)) :
    ∃ y, Q.full.lt y j ∧ ¬D y ∧ Bad B o ρ Q y s := by
  induction h generalizing j s with
  | zero no =>
    obtain ⟨y,l,p⟩ := descend (bad.extend (by decide) (show 14 < 15+0 by decide) 7)
    exact ⟨y,l,fun m => no _ _ inD m l,p⟩
  | @next n D u mono _ ih =>
    suffices all : ∀ k x, D x → u x ≤ k → Bad B o ρ Q x (List.replicate (k+1) (15+n) ++ s) →
        ∃ y, Q.full.lt y x ∧ ¬D y ∧ Bad B o ρ Q y s from
      all _ j inD le_rfl (bad.extend (by omega) (by omega) _)
    intro k
    induction k with
    | zero =>
      intro x m le p
      rw [List.replicate_succ,List.cons_append] at p
      obtain ⟨y,l,out,t⟩ := ih (u x) ⟨m,rfl⟩ p
      exact ⟨y,l,fun hy => out ⟨hy,by have := mono x y m hy l; omega⟩,t⟩
    | succ k prev =>
      intro x m le p
      rw [List.replicate_succ,List.cons_append] at p
      obtain ⟨y,l,out,t⟩ := ih (u x) ⟨m,rfl⟩ p
      by_cases hy : D y
      · have ne : u y ≠ u x := fun eq => out ⟨hy,eq⟩
        have small := mono x y m hy l
        obtain ⟨z,l',m',b'⟩ := prev y hy (by omega) t
        exact ⟨z,earlierQ l' l,m',b'⟩
      exact ⟨y,l,hy,t.trim (by omega)⟩

theorem closed (B : Body) (o : OrderD) (h : Levels Q n (fun _ => True)) :
    (game B o 5).ClosedAt (Inc o) Q (n+2) := by
  intro ρ i w l p a t
  have paid : Pay w (15+n) := by
    change Pay w (bank 5 (n+2)) at p
    exact p.lower (by unfold bank; omega)
  obtain ⟨x,m,e⟩ := paid
  let v := { w with L := max w.L (15+n) }
  have keep : Keep w v (15+n) id :=
    ⟨⟨fun h => h.1,fun _ _ h => h,fun _ => le_rfl,Finset.Subset.refl _,le_max_left ..,
      fun _ _ _ e => e⟩,fun _ _ _ e => e⟩
  have bad : Bad B o ρ Q i [15+n] :=
    ⟨v,⟨l,le_rfl,H.carry (t := num true (.num i)) a keep (show 1 < 15+n by omega),
      H.carry (t := num true (NumF.noneLeast Q)) t keep (show 11 < 15+n by omega)⟩,
      x,whole (w := v) m,le_max_right ..,e,trivial⟩
  obtain ⟨_,_,out,_⟩ := escape h trivial bad
  exact out trivial

theorem script (o : OrderD) (h : Levels Q n (fun _ => True)) : graph.Script o Q :=
  let B : Body := fun _ _ _ _ => False
  ⟨World,game B o 5,rules B o le_rfl,_,n+2,closed B o h,start B o 5 _⟩

theorem omegaScript (o : OrderD) (u : ℕ → ℕ) (h : ∀ i j, Q.full.lt i j → u i < u j) :
    graph.Script o Q := by
  refine script o (.next (n := 0) u (fun x y _ _ l => (h y x l).le) (fun k => .zero ?_))
  exact fun x y m p l => (h y x l).ne (p.2.trans m.2.symm)

#print axioms escape
#print axioms closed
#print axioms script
end R5KFairCompile
