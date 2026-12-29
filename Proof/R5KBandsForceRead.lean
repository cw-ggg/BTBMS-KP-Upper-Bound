import R5KBandsForceNative

/- 把任意数式合约存入有限带图。费用固定在计算带与普通预算之间。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsForce
open OmegaY.PTO OmegaY.PTO.Gap OmegaY.PTO.Gap.Comp OmegaY.PTO.Gap.Comp.Setup
open R5KWorlds (NumF)
open R5KWorlds.NumF
variable {K r m L n : ℕ} {X : Type} [LinearOrder X] [WellFoundedLT X]
  {T : Setup K r m L X} {w u : T.State} {f : X → X} {a b : NumF} {d : Bool}
  {e : ℕ → ℕ} {p q : Prices.Price K X}

def duty (e : ℕ → ℕ) (w : T.State) (h : Bool → NumF → Prop) : Bool → NumF → Prop
  | false, a => ¬h true a
  | true, .test b => b
  | true, .num i => e i ∈ w.tickets
  | true, .imp a b => h true a → ¬h false b
  | true, .all _ A => ∀ i, ¬h false (A i)

def bill (T : Setup K r m L X) (d : Bool) (a : NumF) := T.fixed (r+2) (cost d a)

def step (T : Setup K r m L X) (e : ℕ → ℕ) (w : T.State)
    (h : (u : T.State) → u.b < w.b → Bool → NumF → Prop) (d : Bool) (a : NumF) :=
  ∃ x, ∃ s : w.Site x, T.inWorld w (bill T d a) ∧ T.Edge (bill T d a) x w.b ∧
    ∀ u g (z : World.Future T.W w x u g), ¬T.Win u →
      duty (T:=T) e u (h u (z.bound.trans_lt (w.below _ s.mem))) d a

def H (T : Setup K r m L X) (e : ℕ → ℕ) : T.State → Bool → NumF → Prop :=
  (wellFounded_lt.onFun (f:=fun w : T.State => w.b)).fix (C:=fun _ => Bool → NumF → Prop) (step T e)

theorem holds : H T e w d a ↔ ∃ x, w.Site x ∧ T.inWorld w (bill T d a) ∧
    T.Edge (bill T d a) x w.b ∧ ∀ u g, World.Future T.W w x u g → ¬T.Win u →
      duty (T:=T) e u (H T e u) d a := by
  unfold H
  rw [WellFounded.fix_eq]; simp only [step, exists_prop]

theorem carry (h : H T e w d a) (k : T.Flow w u f p) (l : bill T d a < p) : H T e u d a := by
  obtain ⟨x,s,i,z,t⟩ := holds.mp h
  have m := k.ends _ l _ s z i
  have eq : bill T d a = relabel f (bill T d a) := fixed_map k.toEmbed _ _ i
  rw [← eq] at m
  refine holds.mpr ⟨_,k.sites x s z.lt,?_,m,fun _ _ g => t _ _ (k.toEmbed.later s z.lt g)⟩
  rw [eq]
  exact World.support_map i (fun _ a => k.points _ (by rwa [World.below_iff]))

theorem carryHigh (h : H T e w d a) (k : T.Flow w u f p) (l : r+2 < (ofLex p).1) : H T e u d a :=
  carry h k (Prod.Lex.lt_iff.mpr (.inl l))

theorem expose (loss : ¬T.Win w) (h : H T e w d a) :
    ∃ u f, T.Flow w u f (bill T d a) ∧ ¬T.Win u ∧ w.tickets = u.tickets ∧
      duty (T:=T) e u (H T e u) d a := by
  obtain ⟨x,s,_,edge,t⟩ := holds.mp h
  obtain ⟨v,g,j⟩ := World.copy T.W s edge
  have no : ¬T.Win v := fun a => loss (j.toRebase.raise a)
  exact ⟨_,_,copy_flow _ j,no,j.eq,t _ _ j.body no⟩

theorem conflict (loss : ¬T.Win w) (y : H T e w true a) (z : H T e w false a) : False := by
  obtain ⟨_,_,s,_,_,t⟩ := expose loss z
  exact t (carry y s (T.fixed_lt _ (by simp [cost])))

theorem member (loss : ¬T.Win w) {i : ℕ} (a : H T e w true (.num i)) : e i ∈ w.tickets := by
  obtain ⟨_,_,_,_,eq,t⟩ := expose loss a
  rw [eq]; exact t

theorem truth (loss : ¬T.Win w) {b : Prop} (a : H T e w true (.test b)) : b := by
  obtain ⟨_,_,_,_,_,t⟩ := expose loss a
  exact t

omit [WellFoundedLT X] in
theorem child (T : Setup K r m L X) (d : Bool) (l : a.depth < b.depth) :
    bill T d a < bill T true b := T.fixed_lt _ (by cases d <;> simp [cost] <;> omega)

theorem attempt (loss : ¬T.Win w) (pay : T.Pay w p) (l : q < p) (low : bill T d a < q)
    (fit : ∀ u : T.State, FitsAt q u.b) (s : Finset X) (below : ∀ z ∈ s, z ≤ T.A.sep)
    (key : ∀ u : T.State, s ⊆ u.points → T.inWorld u q) (fixed : ∀ g : X → X,
      (∀ z ∈ s, g z = z) → relabel g q = q) :
    ∃ u f, T.Flow w u f p ∧ ¬T.Win u ∧ T.Pay u q ∧ u.b < w.b ∧
      (H T e u d a ∨ ¬duty (T:=T) e u (H T e u) d a) := by
  let S := insert (T.anchor (cost d a)) s
  obtain ⟨_,f,u,x,c,inc,lt,_⟩ := T.spawn pay S (by
    intro z m; rcases Finset.mem_insert.mp m with rfl|h
    · exact (T.A.below _).le
    exact below z h) (fun _ _ => q) (fun v _ _ i =>
      ⟨l,fit v,key v (fun _ h => i (Finset.mem_insert_of_mem h))⟩)
  by_cases h : ∀ v g, World.Future T.W u x v g → ¬T.Win v → duty (T:=T) e v (H T e v) d a
  · have site := World.ordinal c.new
    exact ⟨_,_,c.toFlow,fun z => loss (c.raise z),c.pay,c.lt,.inl (holds.mpr
      ⟨x,site,fixed_in _ (inc (Finset.mem_insert_self ..)),c.edge.less low
        (T.fixed_fit _ _ site.high),h⟩)⟩
  push Not at h
  obtain ⟨v,g,t,no,bad⟩ := h
  obtain ⟨a',paid⟩ := c.stored _ _ t
  rw [fixed g (fun z m => t.anchors z (World.mem_low.mpr
    ⟨inc (Finset.mem_insert_of_mem m),lt _ (Finset.mem_insert_of_mem m)⟩) (below _ m))] at paid
  exact ⟨_,_,a',no,paid,(t.bound.trans_lt (u.below _ (World.ordinal c.new).mem)).trans c.lt,.inr bad⟩
end R5KBandsForce
