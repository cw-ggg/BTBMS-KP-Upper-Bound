import R5KTripleProtect

/-! A single pair, common to all eligible closed prices for this run. -/
set_option autoImplicit false
namespace R5KTriple
open QB QB.History R5KCollapse R5KCollapse.Price R5KCollapse.FairRun
variable {n : ℕ} {P : Route n} {a b : P.Name} {q : Word P.Name}

theorem rename_Z {X Y : Type} (f : X → Y) (m : ℕ) : rename f (Z m) = Z m := by
  simp [rename,Z,Function.comp_def,moveRow,moveSecond]

theorem seed (n : ℕ) : let P := route (n+2)
    ∃ p v, p < v ∧ v < P.node 0 0 ∧
      ∀ q, Legal q → Closed q → Cheaper q (Z (n+1)) → E P q p v := by
  let P := route (n+2)
  obtain ⟨p,v,l,m,h⟩ := two_points n
  refine ⟨p,v,l,m,?_⟩
  intro q leg closed less
  let zero : P.Name → ℕ := fun _ => 0
  let t : Price := ⟨rename zero q,leg.rename fun x _ hx => (closed x hx).elim⟩
  have fit : FitsAt 0 t := by
    intro i hi
    obtain ⟨x,hx,_⟩ := rename_visible.mp hi
    exact (closed x hx).elim
  have lt : t < Price.top (n+1) := by
    have k := rename_inc (f := zero) less fun x _ hx => (closed x hx).elim
    rw [rename_Z] at k
    exact lt_iff.mpr k
  obtain ⟨s,i,j,e,r,u⟩ := h t fit lt
  refine .single ⟨s,i,j,t,e,r.symm,u.symm,?_⟩
  change q = rename _ (rename zero q)
  rw [rename_twice,closed.rename_eq]

def start (h : a < b) (j : ℕ) : World P :=
  ⟨b,{a},∅,{j},by simpa using h,Finset.singleton_nonempty _⟩

theorem start_pay (h : a < b) (j : ℕ) (e : E P q a b) : Pay (start h j) q :=
  ⟨a,Finset.mem_singleton_self _,e⟩

theorem start_lose (h : a < b) {ρ : ℕ → Ordinal.{0}} {o : P.Name → Ordinal.{0}}
    {j : ℕ} (l : o b < ρ j) : Lose ρ o (start h j) := by
  intro i hi
  obtain rfl := Finset.mem_singleton.mp hi
  exact l

/-- No input graph, assumed starting budget, or semantic transfer function.
The physical well-order is used only to speak of actual ordinal ranks. -/
theorem actual (n : ℕ) (wo : IsWellOrder R4Forest.Below (· < ·)) (ρ : ℕ → Ordinal.{0}) :
    let P := route (n+2)
    let o : P.Name → Ordinal.{0} := @Ordinal.typein _ (· < ·) (P.order wo)
    @Ordinal.type P.Name (· < ·) (P.order wo) < R4Forest.strictRank wo ∧
    ∃ (p v : P.Name) (h : p < v), v < P.node 0 0 ∧
      ∀ j, o v < ρ j → Lose ρ o (start h j) ∧
        ∀ q, Legal q → Closed q → Cheaper q (Z (n+1)) → Pay (start h j) q ∧
          ∀ r, Legal r → Closed r → Cheaper (Z 0) r → Cheaper r q → ∀ I,
            ∃ u f z x, Allocation (start h j) u p q r I f z x ∧ Lose ρ o u ∧ Pay u r ∧
              u.d < v ∧ ∀ t g, Future u t x g → Keep (start h j) t q (g ∘ f) ∧ Pay t r := by
  let P := route (n+2)
  letI := P.order wo
  let o : P.Name → Ordinal.{0} := Ordinal.typein (· < ·)
  have mo : StrictMono o := fun _ _ l => (Ordinal.typein_lt_typein _).mpr l
  obtain ⟨p,v,h,b,all⟩ := seed n
  refine ⟨P.strict wo,p,v,h,b,?_⟩
  intro j l
  have lost := start_lose h (o := o) (ρ := ρ) (j := j) l
  refine ⟨lost,?_⟩
  intro q lq cq lt
  have e := all q lq cq lt
  refine ⟨start_pay h j e,?_⟩
  intro r lr cr high low I
  have top : Cheaper (Z 0) q := List.lex_trans (linear P.Name).row_trans high low
  obtain ⟨u,f,z,x,a⟩ := triple (w := start h j) (fair _) (Finset.mem_singleton_self _) e top lr cr low I
  exact ⟨u,f,z,x,a,a.lose mo.monotone lost,a.pay,a.endpoint.trans_lt h,fun _ _ => a.follow cr⟩

#print axioms seed
#print axioms actual
end R5KTriple
