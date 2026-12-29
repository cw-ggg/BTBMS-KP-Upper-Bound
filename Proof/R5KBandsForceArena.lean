import R5KBandsForceBudget
set_option autoImplicit false
noncomputable section
namespace R5KBandsForce
open OmegaY.PTO OmegaY.PTO.Gap OmegaY.PTO.Gap.Comp OmegaY.PTO.Gap.Comp.Setup
open R5KWorlds (NumF)
open R5KFairCompile (D OrderD Inc)
open R5KLowerGap (Valuation Arena)
open scoped Classical
variable {K r m L i j : ℕ} {S : Aux.Signature K r m} [o : OrderD]
  {e : ℕ → ℕ} {σ ρ : Valuation}

structure Seat (S : Aux.Signature K r m) (L : ℕ) where
  B : Board S L
  w : B.State
  nums : Finset ℕ

def fill (o : OrderD) {B : Board S L} (σ : Valuation) (u : B.State) : B.State :=
  { u with tickets := {i | Inc o u.b < σ i} }

def visible (A : Finset ℕ) : Bool → NumF → Prop
  | true, .num i => i ∈ A
  | _, _ => True

def arena (o : OrderD) (S : Aux.Signature K r m) (L : ℕ) (e : ℕ → ℕ)
    (V : Valuation → Valuation) : Arena D (Seat S L) where
  endAt z := z.w.b
  nums := Seat.nums
  pay k z := z.B.Pay k z.w
  tag ρ z d a := H (z.B.setup (V ρ)) e (fill (B:=z.B) o (V ρ) z.w) d a ∧ visible z.nums d a

variable {B : Board S L} {w u : B.State} {d : Bool} {a : NumF} {V : Valuation → Valuation}
  {z : Seat S L} {A : Finset ℕ}

theorem fill_loss (read : Reading o e ρ σ) (w : B.State) :
    ¬(B.setup σ).Win (fill (B:=B) o σ w) := (loses read).mpr fun _ t => t

theorem extend (read : Reading o e ρ σ) (no : ¬(B.setup σ).Win w)
    (h : H (B.setup σ) e w d a) : H (B.setup σ) e (fill (B:=B) o σ w) d a := by
  have flow : (B.setup σ).Flow w (fill (B:=B) o σ w) id ((B.setup σ).ordBudget 0) := by
    refine ⟨⟨w.boundary,fun _ h => (loses read).mp no _ h,fun _ h => World.lower h,
      fun _ _ _ _ h => h,fun _ _ => le_rfl,fun _ _ _ => rfl,?_,fun _ h _ => h,
      fun _ _ _ => rfl,?_⟩,?_⟩
    · exact fun _ h _ => ⟨⟨h.high,h.whole⟩,h.mem⟩
    · intro j t x y _ _ _ g; rwa [World.move_id]
    intro q _ x _ g _; rw [relabel_id]; exact g
  exact carryHigh h flow (show r+2 < r+4 by omega)

omit o in
theorem grow (sub : z.nums ⊆ A) : visible z.nums d a → visible A d a := by
  cases d <;> cases a <;> first | exact fun t => t | exact fun t => sub t

variable {u : z.B.State}

theorem next (read : Reading o e ρ (V ρ))
    (g : z.B.Go (V ρ) (fill (B:=z.B) o (V ρ) z.w) u i)
    (sub : z.nums ⊆ A) (loss : ∀ j ∈ A, Inc o u.b < ρ j) :
    (arena o S L e V).Next (Inc o) ρ z ⟨z.B,u,A⟩ i := by
  refine ⟨loss,g.paid,sub,?_⟩
  intro d a h _
  exact ⟨extend read g.loss (g.take h.1),grow sub h.2⟩

theorem short (l : (arena o S L e V).losing (Inc o) ρ z)
    (g : z.B.Go (V ρ) (fill (B:=z.B) o (V ρ) z.w) u i) :
    ∀ j ∈ z.nums, Inc o u.b < ρ j :=
  fun j m => ((Ordinal.typein_lt_typein ((· < ·) : D → D → Prop)).mpr g.lt).trans (l j m)

theorem put (read : Reading o e ρ (V ρ)) (l : (arena o S L e V).losing (Inc o) ρ z)
    (g : z.B.Go (V ρ) (fill (B:=z.B) o (V ρ) z.w) u i) (h : H (z.B.setup (V ρ)) e u d a) :
    ∃ A, (arena o S L e V).Next (Inc o) ρ z ⟨z.B,u,A⟩ i ∧
      (arena o S L e V).tag ρ ⟨z.B,u,A⟩ d a := by
  have val := extend read g.loss h
  suffices b : ∃ A, z.nums ⊆ A ∧ (∀ j ∈ A, Inc o u.b < ρ j) ∧ visible A d a by
    obtain ⟨A,s,t,m⟩ := b
    exact ⟨_,next read g s t,val,m⟩
  have k := short l g
  cases d <;> cases a <;> try exact ⟨_,Finset.Subset.refl _,k,trivial⟩
  rename_i j
  refine ⟨insert j z.nums,Finset.subset_insert ..,?_,Finset.mem_insert_self ..⟩
  intro y m
  rcases Finset.mem_insert.mp m with rfl|b
  · rw [← read.main]
    exact (loses read).mp g.loss _ (member g.loss h)
  exact k _ b

theorem rules (S : Aux.Signature K r m) (L : ℕ) (read : ∀ ρ, Reading o e ρ (V ρ)) :
    (arena o S L e V).Rules (Inc o) where
  accept := by
    intro ρ z k j l p m
    obtain ⟨u,g,h|h⟩ := Board.play (B:=z.B) (e:=e) (fill_loss (read ρ) z.w)
      (Board.Pay.replace (B:=z.B) p _) true (.num j)
    · obtain ⟨_,t⟩ := put (read ρ) l g h
      exact ⟨_,t⟩
    obtain ⟨_,r⟩ := g.move
    exact (h (r.tickets (show Inc o z.w.b < V ρ (e j) from (l j m).trans_eq ((read ρ).main j).symm))).elim
  decide := by
    intro ρ z k a l p _
    obtain ⟨u,g,h|h⟩ := Board.decide (B:=z.B) (e:=e) (fill_loss (read ρ) z.w)
      (Board.Pay.replace (B:=z.B) p _) a
    · obtain ⟨_,t,b⟩ := put (read ρ) l g h
      exact ⟨_,t,.inl b⟩
    obtain ⟨_,t,b⟩ := put (read ρ) l g h
    exact ⟨_,t,.inr b⟩
  splitAll := by
    intro ρ z k j A l p h _
    obtain ⟨u,g,t⟩ := Board.fail (B:=z.B) (fill_loss (read ρ) z.w)
      (Board.Pay.replace (B:=z.B) p _) h.1
    change ¬∀ x, ¬H (z.B.setup (V ρ)) e u false (A x) at t
    push Not at t
    obtain ⟨x,b⟩ := t
    obtain ⟨_,r,s⟩ := put (read ρ) l g b
    exact ⟨_,r,x,s⟩
  splitImp := by
    intro ρ z k a b l p h _
    obtain ⟨u,g,t⟩ := Board.fail (B:=z.B) (fill_loss (read ρ) z.w)
      (Board.Pay.replace (B:=z.B) p _) h.1
    change ¬(H (z.B.setup (V ρ)) e u true a → ¬H (z.B.setup (V ρ)) e u false b) at t
    push Not at t
    obtain ⟨_,r,s⟩ := put (read ρ) l g t.1
    exact ⟨_,r,s,extend (read ρ) g.loss t.2,trivial⟩
  useAll := by
    intro ρ z k j A l p h x d _
    obtain ⟨u,g,t⟩ := Board.useAll (B:=z.B) (fill_loss (read ρ) z.w)
      (Board.Pay.replace (B:=z.B) p _) h.1 x d
    obtain ⟨_,r⟩ := put (read ρ) l g t
    exact ⟨_,r⟩
  useImp := by
    intro ρ z k a b l p h y _
    obtain ⟨u,g,t|t⟩ := Board.decide (B:=z.B) (e:=e) (fill_loss (read ρ) z.w)
      (Board.Pay.replace (B:=z.B) p _) b
    · exact (against g.loss (g.take h.1) (g.take y.1) t).elim
    obtain ⟨_,r⟩ := put (read ρ) l g t
    exact ⟨_,r⟩
  member _ h := h.2
  truth := by
    intro ρ z b _ h
    exact truth (fill_loss (B:=z.B) (read ρ) z.w) h.1
  drop := by
    intro ρ z k l p
    obtain ⟨u,g,_⟩ := Board.decide (B:=z.B) (e:=e) (fill_loss (read ρ) z.w)
      (Board.Pay.replace (B:=z.B) p _) (.test True)
    exact ⟨_,next (read ρ) g (Finset.Subset.refl _) (short l g),g.lt⟩
  insert := by
    intro ρ z k l p i t
    refine ⟨{z with nums := insert i z.nums},⟨?_,p,Finset.subset_insert ..,?_⟩,Finset.mem_insert_self ..⟩
    · intro j m
      rcases Finset.mem_insert.mp m with rfl|m
      · exact t
      exact l j m
    intro d a h _; exact ⟨h.1,grow (Finset.subset_insert ..) h.2⟩
  weaken := by
    intro z k j p l
    exact Board.Pay.lower (B:=z.B) p l

#print axioms rules
end R5KBandsForce
