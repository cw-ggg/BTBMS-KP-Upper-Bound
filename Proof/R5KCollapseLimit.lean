import R5KCollapseBounds

/-! A common stage for actual edges with differently born supports. -/
set_option autoImplicit false
namespace R5KCollapse
open QB QB.History QB.History.Phys Price
variable {X Y Z' : Type} {U V : Word X}

theorem rename_on {f g : X → Y} (h : ∀ x, Visible U x → f x = g x) : rename f U = rename g U := by
  apply List.map_congr_left
  rintro ⟨p,q⟩ e
  cases q with
  | label x => simp [moveRow,moveSecond,h x ⟨_,e,rfl⟩]
  | _ => rfl

theorem rename_twice (g : Y → Z') (f : X → Y) (U : Word X) :
    rename g (rename f U) = rename (g ∘ f) U := by
  simp only [rename,List.map_map]
  apply List.map_congr_left
  rintro ⟨_,v⟩ _; cases v <;> simp [moveRow,moveSecond]

theorem rename_inc [LinearOrder X] [LinearOrder Y] {f : X → Y}
    (h : Below (· < ·) U V) (m : ∀ x y, Visible U x → Visible V y → x < y → f x < f y) :
    Below (· < ·) (rename f U) (rename f V) := by
  induction h with
  | nil => exact .nil
  | cons _ ih =>
    apply List.Lex.cons; apply ih
    rintro x y ⟨a,e,r⟩ ⟨b,k,l⟩
    exact m _ _ ⟨_,List.mem_cons_of_mem _ e,r⟩ ⟨_,List.mem_cons_of_mem _ k,l⟩
  | @rel a _ b _ l =>
    apply List.Lex.rel
    rcases a with ⟨p,u⟩; rcases b with ⟨q,v⟩
    simp only [rowLT,moveRow,Option.map_id_fun] at l ⊢
    rcases l with l|⟨l,k⟩
    · exact .inl l
    refine .inr ⟨l,?_⟩
    cases u <;> cases v <;> simp_all [moveSecond,secondLT]
    exact m _ _ ⟨_,List.mem_cons_self,rfl⟩ ⟨_,List.mem_cons_self,rfl⟩ k

namespace Route
variable {n i s t : ℕ} {P : Route n} {a b : P.Name} {q : Word P.Name} {p : Price}

theorem node_pos (ha : a.born ≤ t) : P.node t (P.pos a t) = a :=
  uniq (P.node_spec (width ha)).1 ha (P.node_spec (width ha)).2

def At (P : Route n) (t : ℕ) (a b : P.Name) (q : Word P.Name) :=
  a.born ≤ t ∧ b.born ≤ t ∧ ∃ p, Paid (P.graph t) (P.pos a t) (P.pos b t) p ∧
    q = rename (P.node t) p.word

theorem Edge.eventually (e : P.Edge a b q) (h : P.Fair) :
    ∃ s, ∀ t ≥ s, P.At t a b q := by
  obtain ⟨s,i,j,r,w,rfl,rfl,rfl⟩ := e
  obtain ⟨hi,hj⟩ := w.bounds
  refine ⟨s,?_⟩
  intro t l
  have x := P.forward l (hi.trans hj)
  have y := P.forward l hj
  refine ⟨(P.node_spec (hi.trans hj)).1.trans l,(P.node_spec hj).1.trans l,
    tag (P.carry s t) r,?_,?_⟩
  · rw [← x,← y,(P.node_spec (a := P.carry s t i) (P.follow_width l (hi.trans hj))).2,
      (P.node_spec (a := P.carry s t j) (P.follow_width l hj)).2]
    exact carry_paid h.full l w
  · rw [P.retag]
    exact rename_on fun u v => (P.forward l ((w.1 u v).trans_le (hi.trans hj))).symm

def VisibleAt (P : Route n) (t : ℕ) (q : Word P.Name) (p : Price) :=
  q = rename (P.node t) p.word ∧ FitsAt (P.graph t).width p

theorem visible_at (h : Paid (P.graph t) i s p) (e : q = rename (P.node t) p.word) :
    P.VisibleAt t q p := ⟨e,h.1.mono (h.bounds.1.trans h.bounds.2)⟩

theorem VisibleAt.born (h : P.VisibleAt t q p) : ∀ x, Visible q x → x.born ≤ t := by
  intro x e
  rw [h.1] at e
  obtain ⟨v,hv,rfl⟩ := rename_visible.mp e
  exact (P.node_spec (h.2 _ hv)).1

theorem VisibleAt.inverse (h : P.VisibleAt t q p) (f : ℕ → X) :
    rename (fun x => f (P.pos x t)) q = rename f p.word := by
  rw [h.1,rename_twice]
  exact rename_on fun x hx => congrArg f (P.node_spec (h.2 _ hx)).2

theorem VisibleAt.lt {u : Price} {w : Word P.Name} (h : P.VisibleAt t q p)
    (k : P.VisibleAt t w u) (l : Below (· < ·) q w) : p < u := by
  have r := rename_inc (f := fun x => P.pos x t) l
    (fun x y hx hy e => (lt_at (h.born x hx) (k.born y hy)).mp e)
  rw [← show (fun x => id (P.pos x t)) = (fun x => P.pos x t) from rfl,
    h.inverse id,k.inverse id] at r
  change Below NLT (tag unitSite p).word (tag unitSite u).word at r
  rw [tag_unit,tag_unit] at r; exact lt_iff.mpr r

theorem eventually_all {R : X → ℕ → Prop} (L : List X)
    (g : ∀ x ∈ L, ∃ s, ∀ t ≥ s, R x t) : ∃ s, ∀ t ≥ s, ∀ x ∈ L, R x t := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons x L ih =>
    obtain ⟨a,h⟩ := g _ List.mem_cons_self
    obtain ⟨b,k⟩ := ih fun y hy => g _ (List.mem_cons_of_mem _ hy)
    exact ⟨max a b,fun t l => List.forall_mem_cons.mpr
      ⟨h t ((le_max_left ..).trans l),k t ((le_max_right ..).trans l)⟩⟩

end Route
end R5KCollapse
