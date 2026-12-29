import R5KBandsIterateTable

set_option autoImplicit false
noncomputable section
namespace R5KBandsIterate
open R5KLowerRestart R5KLowerRestart.FairRun
open R5KLowerGap (J prices between)
open OmegaY.PTO R5KFullRoute Ordinal OneY.PairPTO
open R5KPriceRanks.Moving (C val)
open R5KIndexedHost (level normal)

abbrev Edge (n : ℕ) (x y : X) := FairRun.route.Edge x y (fun _ => J n)

theorem fresh {x y : X} {q : BTBMS.Key} (h : FairRun.route.Edge x y (fun _ => q))
    (n : ℕ) (l : J n < q) (S : List X) (s : ∀ z ∈ S, z < x) :
    ∃ w, Edge n w x ∧ ∀ z ∈ S, z < w := by
  have e := Route.weaken h (Price.rung_fits n 0) (between n).1 l.le
  obtain ⟨f,u⟩ := Route.batch fair h (x::S) (List.forall_mem_cons.mpr
    ⟨h.lt,fun z m => (s z m).trans h.lt⟩) [] (by simp) [(x,fun _ => J n)] (by
      intro r m; obtain rfl := List.mem_singleton.mp m; exact ⟨e,0,fun _ _ => l⟩)
  refine ⟨f x,u.terminal _ List.mem_cons_self,fun z m => ?_⟩
  have a := List.mem_cons_of_mem x m
  exact (u.fixed z a (s z m)).symm.trans_lt (u.mono z a x List.mem_cons_self (s z m))

theorem supply (n : ℕ) (S : List C) :
    ∃ p E : C, Edge n (val p) (val E) ∧ ∀ z ∈ S, z < p := by
  obtain ⟨v,e,t⟩ := fresh (x:=a) (y:=b) graph.initial (n+1) (between _).2 (S.map val) (by
    intro x m; obtain ⟨z,_,rfl⟩ := List.mem_map.mp m; exact z.property)
  obtain ⟨w,f,r⟩ := fresh e n (prices (Nat.lt_succ_self _)) _ t
  have h : w < a := f.lt.trans e.lt
  exact ⟨⟨⟨w,h.trans before⟩,h⟩,⟨⟨v,e.lt.trans before⟩,e.lt⟩,f,
    fun z m => r _ (List.mem_map_of_mem m)⟩

theorem insert {p E : C} {n : ℕ} (h : Edge (n+1) (val p) (val E))
    (S : List C) (l : ∀ z ∈ S, z < p) :
    ∃ x : C, Edge n (val x) (val p) ∧ ∀ z ∈ S, z < x := by
  obtain ⟨w,f,r⟩ := fresh h n (prices (Nat.lt_succ_self _)) (S.map val) (by
    intro x m; obtain ⟨z,k,rfl⟩ := List.mem_map.mp m; exact l z k)
  have b : val p < a := p.property
  exact ⟨⟨⟨w,f.lt.trans p.val.property⟩,f.lt.trans b⟩,f,fun z m => r _ (List.mem_map_of_mem m)⟩

abbrev pos (o : OrderD) : C → Ordinal.{0} := by
  letI := o
  exact fun x => typein ((· < ·) : C → C → Prop) x

abbrev cutRank (o : OrderD) := @typein D (· < ·) o graph.a

theorem inc (o : OrderD) : StrictMono (pos o) := by
  letI := o
  exact fun _ _ l => (typein_lt_typein _).mpr l

theorem under (o : OrderD) (p : C) : pos o p < cutRank o := by
  letI := o
  exact (typein_lt_type ((· < ·) : C → C → Prop) p).trans_eq (type_subrel ((· < ·) : D → D → Prop) graph.a)

theorem seed (o : OrderD) {p E : C} (h : Strong p E) : omegaType ≤ pos o p := by
  letI := o
  letI : Countable X := Function.Injective.countable (f:=fun x : X => (x.born,x.original))
    (fun _ _ l => Route.Name.ext (Prod.mk.inj l).1 (Prod.mk.inj l).2)
  apply omegaType_le_scales.trans
  apply Ordinal.iSup_le
  intro K
  apply (scale_lub K).2
  rintro _ ⟨r,rfl⟩
  exact (make K (r+2) p E h).smaller.le

theorem fixed (o : OrderD) {p E : C} (h : Strong p E) (k : ℕ) :
    level k (pos o p) = pos o p := by
  letI := o
  let W := (make 1 (k+1) p E h).project
  exact R5KIndexedHost.fixed W (k:=k) (x:=W.left) (b:=W.right) (fun j l => W.initial j l)

theorem higher (o : OrderD) {p E : C} (h : Edge 2 (val p) (val E)) : omegaType < pos o p := by
  obtain ⟨x,f,_⟩ := insert (p:=p) (E:=E) h [] (by simp)
  exact (seed o f).trans_lt (inc o (show x < p from f.lt))

theorem weaken {p E : C} {n : ℕ} (h : Edge (n+1) (val p) (val E)) : Strong p E :=
  Route.weaken h (Price.rung_fits 1 0) (between 1).1 (prices.monotone (by omega))
end R5KBandsIterate
