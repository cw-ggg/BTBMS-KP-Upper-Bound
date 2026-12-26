import R5TRPriceRange
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5TRPrice
open R5TRTrack R5WCode Encodable Denumerable
open TBMS.Native (Expr Column)
open Primrec (fst snd const)
noncomputable section

def father (x : Expr) (b : Addr) := (slot x (b,0)).bind fun e => resolve b (e.1-1)

def Above (x : Expr) := Relation.ReflTransGen (fun b a => father x b = some a)

theorem pr_father : Primrec (fun z : Expr × Addr => father z.1 z.2) :=
  Primrec.option_bind (pr_slot.comp (fst.pair (snd.pair (const 0))))
    (.mk (pr_resolve.comp ((snd.comp fst).pair (Primrec.nat_sub.comp (fst.comp snd) (const 1)))))

def climb (x : Expr) (a b : Addr) := if b = a then b else (father x b).getD b

def halt (x : Expr) (a b : Addr) := (climb x a)^[number b] b

theorem pr_halt : Primrec (fun z : (Expr × Addr) × Addr => halt z.1.1 z.1.2 z.2) :=
  Primrec.nat_iterate (h:=fun (z : (Expr × Addr) × Addr) => climb z.1.1 z.1.2) (pr_number.comp snd) snd
    (.mk (Primrec.ite (Primrec.eq.comp snd (snd.comp (fst.comp fst))) snd
      (Primrec.option_getD.comp (pr_father.comp ((fst.comp (fst.comp fst)).pair snd)) snd)))

variable {x : Expr} {a b : Addr}

theorem fatherLt (h : father x b = some a) : number a < number b := by
  obtain ⟨_,_,u⟩ := Option.bind_eq_some_iff.mp h
  have k := resolve_true _ _ _ u
  unfold number
  rw [BTBMS.ColAddr.resolve_num k]
  exact BTBMS.ColAddr.resolve_lt k

theorem aboveLe (h : Above x b a) : number a ≤ number b := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact (fatherLt e).le.trans ih

theorem accurate : halt x a b = a ↔ Above x b a := by
  suffices ∀ n b, number b ≤ n → ((climb x a)^[n] b = a ↔ Above x b a) from this _ _ le_rfl
  intro n
  induction n with
  | zero =>
    intro c l
    refine ⟨fun e => by change c = a at e; subst c; exact .refl,fun h => ?_⟩
    rcases h.cases_head with e|⟨_,g,_⟩
    · exact e
    exact ((Nat.not_lt_zero _) ((fatherLt g).trans_le l)).elim
  | succ n ih =>
    intro c l
    by_cases e : c = a
    · subst c
      exact ⟨fun _ => .refl,fun _ => Function.iterate_fixed (by simp [climb]) _⟩
    rw [Function.iterate_succ_apply]
    have split (h : Above x c a) : ∃ d, father x c = some d ∧ Above x d a :=
      h.cases_head.resolve_left e
    cases g : father x c with
    | none =>
      have eq : climb x a c = c := by simp [climb,e,g]
      rw [eq,Function.iterate_fixed eq]
      refine ⟨fun h => (e h).elim,fun h => ?_⟩
      obtain ⟨_,t,_⟩ := split h
      rw [g] at t; cases t
    | some d =>
      have eq : climb x a c = d := by simp [climb,e,g]
      rw [eq,ih d (Nat.le_of_lt_succ ((fatherLt g).trans_le l))]
      refine ⟨fun h => h.head g,fun h => ?_⟩
      obtain ⟨_,t,r⟩ := split h
      rw [g] at t; cases t; exact r

/-- Each address contributes one column and the slots in that row. -/
def weight (x : Expr) (a : Addr) (i : ℕ) :=
  let b := ofNat Addr i
  if halt x a b = a then ((column x b).map fun c => c.entries.length + 1).getD 0 else 0

def mass (x : Expr) (a : Addr) := ((addresses x).map (weight x a)).sum

theorem pr_weight : Primrec (fun z : (Expr × Addr) × ℕ => weight z.1.1 z.1.2 z.2) := by
  have b := (Primrec.ofNat Addr).comp (snd (α:=Expr × Addr))
  exact Primrec.ite (Primrec.eq.comp (pr_halt.comp (fst.pair b)) (snd.comp fst))
    (Primrec.option_getD.comp (Primrec.option_map (pr_column.comp ((fst.comp fst).pair b))
      (.mk (Primrec.succ.comp (pr_count.comp snd)))) (const 0)) (const 0)

theorem pr_mass : Primrec (fun z : Expr × Addr => mass z.1 z.2) := by
  refine (Primrec.list_foldr (h:=fun z (u : ℕ × ℕ) => weight z.1 z.2 u.1 + u.2)
    (pr_addresses.comp fst) (const 0) (.mk (Primrec.nat_add.comp
    (pr_weight.comp (fst.pair (fst.comp snd))) (snd.comp snd)))).of_eq ?_
  intro z
  simp only [mass,List.sum_eq_foldr,List.foldr_map]

end
end R5TRPrice
