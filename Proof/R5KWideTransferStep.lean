import R5KWideTransferMixed

/-! 对每个真实登记表，任意充分晚阶段可在一棵森林同时读取，之后仍能到达指定落点。 -/
set_option autoImplicit false
noncomputable section
namespace R5KWideTransfer
open BTBMS QB.History.Phys R5KLowerRestart Route FairRun R5KFullRoute
open R5KWideSeed Frozen Joint
open OmegaY.PTO.Gap

structure Pack where
  rows : List route.Triple
  ok : ∀ e ∈ rows, route.Edge e.1 e.2.1 e.2.2

def Pack.merge (L K : Pack) : Pack :=
  ⟨L.rows ++ K.rows,fun e h => (List.mem_append.mp h).elim (L.ok e) (K.ok e)⟩

def Pack.ofJoint (L : List Request) : Pack := by
  refine ⟨L.flatMap Request.ledger,?_⟩
  intro e he
  obtain ⟨r,_,k⟩ := List.mem_flatMap.mp he
  exact r.paid _ k

def Table.pack {Q : Declared.Order} {S : Finset (Row Q)} {n : ℕ} (t : Table S n) : Pack := by
  refine ⟨t.internal n ++ (t.ends n).map (fun e => (e.1,t.tip,e.2)),?_⟩
  intro e he
  rcases List.mem_append.mp he with h|h
  · obtain ⟨x,hx,y,hy,l,rfl⟩ := t.mem.mp h
    exact t.inner x hx y hy l
  obtain ⟨z,k,rfl⟩ := List.mem_map.mp h
  obtain ⟨x,v,rfl⟩ := List.mem_map.mp k
  exact t.last _ (Finset.mem_toList.mp v)

def Pack.Read (L : Pack) (t : ℕ) := ∀ e ∈ L.rows, route.At t e.1 e.2.1 e.2.2

theorem Pack.late (L : Pack) : ∃ k, ∀ t ≥ k, L.Read t :=
  eventually_all (R := fun (d : route.Triple) t => route.At t d.1 d.2.1 d.2.2) L.rows
    (fun _ hd => (L.ok _ hd).eventually fair)

variable {E G H : BTBMS.Std}

def Seen (E G : BTBMS.Std) (L : Pack) (t : ℕ) := L.Read t ∧ ∃ F : BTBMS.Std,
  F.val < E.val ∧ G.val ≤ F.val ∧ route.Display t F.val L.rows

def Step (E G : BTBMS.Std) := G.val < E.val ∧ ∀ L : Pack, ∃ k, ∀ t ≥ k, Seen E G L t

theorem Step.lower (h : Step E G) (l : H.val ≤ G.val) : Step E H := by
  refine ⟨l.trans_lt h.1,fun L => ?_⟩
  obtain ⟨k,u⟩ := h.2 L
  refine ⟨k,fun t b => ?_⟩
  obtain ⟨a,F,m,g,d⟩ := u t b
  exact ⟨a,F,m,l.trans g,d⟩

theorem native (i : Joint.Cell) (v : Can E.val i.1 i.2) : Step E (stack i).val := by
  have below : place i < E.val := (showAll E.property v []).strict
  refine ⟨below,fun L => ?_⟩
  obtain ⟨a,u⟩ := arrive E.property v
  obtain ⟨b,w⟩ := L.late
  refine ⟨a+b,fun t h => ?_⟩
  obtain ⟨F,l,g,_,z⟩ := u t (by omega)
  have paid := w t (by omega)
  exact ⟨paid,⟨F,g⟩,l,(block (3*i.1) route).least i.2 t ⟨F,g⟩ z,
    display (real z) _ paid⟩

theorem bound (P : Route) (t : ℕ) {i j : ℕ} {p : Price} (h : (P.graph t).reg i j p) :
    p ≤ Price.top := by
  induction t generalizing i j p with
  | zero => exact P.start.first h
  | succ t ih =>
    rcases (P.step t).source h with ⟨x,y,q,e,_,_,l⟩|⟨q,e,_,l⟩|⟨q,e,_,l⟩
    · have a := (Price.lift_mono (P.step t).c ((P.step t).u-(P.step t).c)) (ih e)
      rw [Price.lift_fixed (Price.top_fits _)] at a
      exact l.trans a
    · exact l.trans (ih e)
    obtain ⟨_,r,v,u,_⟩ := ((P.step t).legal (i,q) e).1
    exact l.trans (u.trans (ih v))

theorem whole {i j n : ℕ} {q : Key} (l : i < j) (m : j ≤ n) (p : q ≤ Price.top.key) :
    Trace (strip n) q j i := by
  have path (a : ℕ) (r : a < n) : Pointer (strip n) q (a+1) a := by
    obtain ⟨A,H,g,v,k,e⟩ := wire r
    exact ⟨A,H,g,v,k,p.trans e⟩
  induction j, l using Nat.le_induction with
  | base => exact .single (path i m)
  | succ j _ ih => exact .head (path _ m) (ih (by omega))

theorem scan (L : Pack) (t : ℕ) (v : L.Read t) :
    route.Display t (strip ((route.graph t).width + 1)) L.rows := by
  refine ⟨unitSite,fun d hd => ?_⟩
  obtain ⟨_,_,p,h,w⟩ := v _ hd
  have b := h.bounds
  unfold Visible
  rw [inverse h w]
  apply whole b.1 (by omega)
  obtain ⟨_,_,e,l,_⟩ := h
  exact (show tag unitSite p ≤ Price.top by rw [tag_unit]; exact l.trans (bound _ _ e))

theorem entry : Step R5KLowerGap.fourth R5KWideSeed.top := by
  refine ⟨top_lt,fun L => ?_⟩
  obtain ⟨k,u⟩ := L.late
  refine ⟨k,fun t b => ?_⟩
  let n := (route.graph t).width
  have path := gate.reach.then_pos (.single (issue (n+1)))
  exact ⟨u t b,⟨_,path.reach.std (.seed 4)⟩,R5KUpper.reach_lt (.seed 4) (by decide +kernel) path,
    (above n).le,scan _ _ (u t b)⟩

#print axioms native
#print axioms entry
end R5KWideTransfer
