import R5NewModesRead

/-! 矩阵在完整赋值和小表之间的语义接口。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Low.Small
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation R5TranslateVerified
open R5TranslateLow
variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {t : Obj D}
    (T : Tags R A B V t)

structure Table where
  a : Obj D
  g : Obj D
  look : Obj D → Obj D → Obj D → Prop
  has : W.has a
  truth : W.has g
  plain : LocalRow W look
  write : Obj D → M.N → Obj D → Obj D → Prop
  keep : ∀ {y i v z}, write y i v z → mem z a ∧ look z (natObj D i) v ∧
    ∀ j, i ≠ j → ∀ w, mem w (B false) → look y (natObj D j) w → look z (natObj D j) w
  number : ∀ y, mem y a → ∀ i n, ∃ z, write y i (T.N n) z
  real : ∀ y, mem y a → ∀ i x, ∃ z, write y i (T.X x) z
  eq : ∀ y, mem y a → ∀ i j u v, mem u (B false) → mem v (B false) →
    look y (natObj D i) u → look y (natObj D j) v → (Sat D g (Eqn R i j) y ↔ u=v)
  rel : ∀ y, mem y a → ∀ k i j u v, mem u (B false) → mem v (B false) →
    look y (natObj D i) u → look y (natObj D j) v →
    (Sat D g (Rel R k i j) y ↔ V (natObj D k) u v)
  neg : ∀ y, mem y a → ∀ p, Sat D g (neg R p) y ↔ ¬ Sat D g p y
  conj : ∀ y, mem y a → ∀ p q, Sat D g (Con R p q) y ↔ Sat D g p y ∧ Sat D g q y
  num : ∀ y, mem y a → ∀ i p, Sat D g (allAt R 0 i p) y ↔
    ∀ n z, write y i (T.N n) z → Sat D g p z
  set : ∀ y, mem y a → ∀ i p, Sat D g (allAt R 1 i p) y ↔
    ∀ x z, write y i (T.X x) z → Sat D g p z

variable {T}
def Agree (S : Table T) (F : Bool → Obj D) (s : Bool) (e p : M.N) (y z : Obj D) :=
  ∀ k, k ≤ 2 → ∀ i, i < width R p → ¬ (s = true ∧ k = 2 ∧ i = R.S R.zero) →
    R.S (dep R p) < dest R k e i ∧ ∀ v, mem v (B false) →
      Pool.look F false y (natObj D (dest R k e i)) v → S.look z (natObj D (dest R k e i)) v

end R5NewClock.Proof.Low.Small
