import R5KWideTransferLoss

/-! 同一原行控制真实下降和混合反射。落点可继续响应任何新要求。 -/
set_option autoImplicit false
noncomputable section
namespace R5KWideTransfer
open BTBMS QB.History.Phys R5KLowerRestart Route FairRun R5KFullRoute R5KWideSeed
open OmegaY.PTO.Gap Ordinal R5TRExtraComplete
variable {E G : BTBMS.Std} {Q : Declared.Order} {S : Finset (Row Q)} {n : ℕ}

def Delivery (E G : BTBMS.Std) (L : Pack) (t : ℕ) := L.Read t ∧
    ∃ (F : BTBMS.Std) (p q : List ℕ), p ≠ [] ∧ Path E.val F.val p ∧
      route.Display t F.val L.rows ∧ Path F.val G.val q ∧ follow E.val (p ++ q) = some G.val

theorem deliver (h : Step E G) (L : Pack) : ∃ k, ∀ t ≥ k, Delivery E G L t := by
  obtain ⟨k,u⟩ := h.2 L
  refine ⟨k,fun t v => ?_⟩
  obtain ⟨a,F,d,r,w⟩ := u t v
  obtain ⟨p,g⟩ := locate E F d.le
  obtain ⟨q,z⟩ := locate F G r
  have ne : p ≠ [] := by
    intro e
    have k := g.read.1
    rw [e] at k
    exact d.ne (Option.some.inj k).symm
  exact ⟨a,F,p,q,ne,g,w,z,by rw [follow_append,g.read.1]; exact z.read.1⟩

def receipt (b : Buffer S (n+1)) (c : Row Q) (hc : c ∈ S) (L : Pack) :=
  L.merge (b.read.pack.merge (b.turn c hc).read.pack)

/-- 降到 y 时，y 既指明普通落点，也指明表中的控制名。额外真请求可在末尾再给。 -/
theorem strategy (h : Game E Q) :
    ∃ f : Prior Q ↪r earlier E,
    (∀ x L, ∃ k, ∀ t ≥ k, Delivery E (f x).val L t) ∧
    ∀ x y, Prior Q y x → ∀ (S : Finset (Row Q)) (hy : y ∈ S) (n : ℕ)
      (b : Buffer S (n+1)),
        route.Reflected (b.read.slot y) b.read.tip (S.toList.map b.read.slot)
          (b.read.internal n) (b.read.ends n) (b.copy y hy) ∧
        ∀ L : Pack, ∃ k, ∀ t ≥ k,
          Delivery (f x).val (f y).val (receipt b y hy L) t := by
  obtain ⟨f⟩ := place h
  exact ⟨f,fun x => deliver (f x).property.2,fun x y l _ hy _ b =>
    ⟨b.reflect y hy,fun L => deliver ((f x).property.1 _ (f.map_rel_iff.mpr l)) _⟩⟩

/-- 在下一较小行继续时，旧支撑中低于该行的项目逐个保持原名。 -/
theorem retain (b : Buffer S (n+1)) (y : Row Q) (hy : y ∈ S)
    (T : Finset (Row Q)) (u : T ⊆ S) (l : ∀ z ∈ T, Prior Q z y) :
    ∃ v : Buffer T n, v.read.tip = b.read.slot y ∧
      ∀ z ∈ T, v.read.slot z = (b.turn y hy).read.slot z ∧ v.read.slot z = b.read.slot z := by
  let w := b.turn y hy
  have d : gap T.card n ≤ gap S.card n :=
    Nat.pow_le_pow_left (Nat.add_le_add_right (Finset.card_le_card u) 1) n
  let v : Buffer T n := {
    pos := w.pos
    stop := w.stop
    base := fun x h => (Nat.add_le_add_left d _).trans (w.base x (u h))
    apart := fun x h z e r => (Nat.add_le_add_left d _).trans (w.apart x (u h) z (u e) r)
    endLt := fun x h => w.endLt x (u h) }
  exact ⟨v,rfl,fun z h => ⟨rfl,b.fixed y hy (l z h)⟩⟩

open R5KFairOrdinary (o M B)
open R5KLowerGap (fourth)

theorem separation (h : M < κ) : ∃ Q, SourceTree Q ∧ ¬Joint.Plays Q ∧
    (∀ n, ¬Erase Q n) ∧ Game fourth Q ∧ ∃ f : Prior Q ↪r earlier fourth,
      ∀ x y, Prior Q y x → ∀ (S : Finset (Row Q)) (hy : y ∈ S) (n : ℕ)
        (b : Buffer S (n+1)) (L : Pack), ∃ k, ∀ t ≥ k,
          Delivery (f x).val (f y).val (receipt b y hy L) t := by
  obtain ⟨Q,s,_,g,r,_,e,_⟩ := witness h
  obtain ⟨f,_,p⟩ := strategy g
  exact ⟨Q,s,r,e,g,f,fun x y l S a n b => (p x y l S a n b).2⟩


/-- 原积首败处直接保留所有段号，唯一附加行落到 ready。 -/
structure Address (Q : Declared.Order) where
  root : Row Q
  last : ∀ x, x = root ∨ Prior Q x root
  cell : Subrel (Prior Q) (fun x => Prior Q x root) ≃r order

def Address.mark (a : Address Q) (x : Row Q) : BTBMS.Std := by
  classical
  exact if h : Prior Q x a.root then (stack (a.cell ⟨x,h⟩)).val else top

theorem addressable (e : Q.otp = Order.succ (M * omega0)) : Nonempty (Address Q) := by
  letI := Q.wo
  letI := o
  obtain ⟨z,u⟩ := typein_surj (Prior Q) ((Order.lt_succ _).trans_eq e.symm)
  have lt (x : Row Q) : typein (Prior Q) x ≤ typein (Prior Q) z := by
    rw [u]
    exact Order.lt_succ_iff.mp ((typein_lt_type (Prior Q) x).trans_eq e)
  obtain ⟨f⟩ := type_eq.mp ((type_subrel _ z).trans (u.trans Joint.size.symm))
  refine ⟨z,fun x => ?_,f⟩
  rcases (lt x).eq_or_lt with t|t
  · exact .inl (typein_injective _ t)
  exact .inr ((typein_lt_typein _).mp t)

namespace Address
variable (a : Address Q)

theorem root_eq : a.mark a.root = top := by
  classical
  letI := Q.wo
  unfold mark
  exact dif_neg (fun l => (lt_irrefl _) ((typein_lt_typein (Prior Q)).mpr l))

theorem during {x : Row Q} (h : Prior Q x a.root) :
    a.mark x = (stack (a.cell ⟨x,h⟩)).val := by
  classical
  unfold mark; rw [dif_pos h]

theorem first (x : Row Q) : Step fourth (a.mark x) := by
  rcases a.last x with rfl|h
  · rw [a.root_eq]; exact entry
  rw [a.during h]; exact entry.lower (stack _).property.le

theorem step {x y : Row Q} (l : Prior Q y x) : Step (a.mark x) (a.mark y) := by
  letI := Q.wo
  rcases a.last x with rfl|h
  · rw [a.root_eq,a.during l]; exact native _ (Joint.start _)
  have p : Prior Q y a.root := (typein_lt_typein _).mp
    (((typein_lt_typein _).mpr l).trans ((typein_lt_typein _).mpr h))
  rw [a.during h,a.during p]
  exact native _ (Joint.can (a.cell.map_rel_iff.mpr l))

theorem branch (x y : Row Q) (l : Prior Q y x) (hy : y ∈ S) (b : Buffer S (n+1))
    (L : Pack) : ∃ k, ∀ t ≥ k, Delivery (a.mark x) (a.mark y) (receipt b y hy L) t :=
  deliver (a.step l) _
end Address

theorem addressed (h : M < κ) : ∃ Q, SourceTree Q ∧ Q.otp = Order.succ (M * omega0) ∧
    ¬Joint.Plays Q ∧ (∀ n, ¬Erase Q n) ∧ Nonempty (Address Q) ∧ Game fourth Q ∧
    ∃ P, Slice Q P ∧ Critical o P ∧ Game fourth P := by
  obtain ⟨Q,s,e,g,r,_,a,p⟩ := witness h
  exact ⟨Q,s,e,r,a,addressable e,g,p⟩

#print axioms strategy
#print axioms retain
#print axioms separation
#print axioms Address.branch
#print axioms addressed
end R5KWideTransfer
