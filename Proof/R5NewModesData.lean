import R5NewClockTags

/-! 原低型模式的内部码、赋值写入及矩阵对齐接口。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Low
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation R5TranslateVerified
open R5TranslateLow
open R5UpperChecker (emit put)
open GapStudy.RealClock.Syntax (clock cut edge)
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {t : Obj D}

/-- 保留原低型翻译的语法证明及递归表的界。 -/
structure Call (e p : M.N) : Prop where
  syn : Syntax R R.zero p
  closed : ∃ n l, p < n ∧ R5TranslateLow.Fits R l e p ∧ R5TranslateLow.Forest R l n

def allF (j : ℕ) (p : M.N) := ex R 6 (num R (j-1)) p
def someF (p : M.N) := neg R (allF R 2 (neg R p))
def fresh (p : M.N) := R.S (R.S (dep R p))
def raw (p : OneY.PairPTO.ACA.Second.Formula) := T.eval R (T.fixed p) R.zero

theorem raw_eq (p : OneY.PairPTO.ACA.Second.Formula) (x : M.N) :
    T.eval R (T.fixed p) x = raw R p := by
  unfold raw
  induction p <;> simp only [T.fixed,T.eqn,T.mem,T.rel,T.nt,T.conj,T.someN,T.someS,T.eval, *]

def pre := Con R (raw R (put GapStudy.GapNext.Weak.Syntax.tagGuard)) (raw R (emit clock))
def gate := raw R (put (.elem 0 1))
def past := raw R (put cut)
def digit := raw R (put (edge 1 1 0))
def bitCode (b : M.N) := both R (digit R) b
def hist (b : M.N) := Con R (past R) (allF R 1 (bitCode R b))
def stage (b : M.N) := imp R (gate R) (someF R (hist R b))
def rows (b : M.N) := allF R 1 (stage R b)
def ax (b : M.N) := imp R (pre R) (someF R (rows R b))

theorem ax_eq (b : M.N) : T.eval R shell b = ax R b := by
  simp only [shell,topEx,T.arr,T.both,T.conj,T.someS,T.nt,T.eval,raw_eq]
  rfl

def Fname (b : M.N) := fresh R (neg R (rows R b))
def iname (b : M.N) := fresh R (stage R b)
def Hname (b : M.N) := fresh R (neg R (hist R b))
def xname (b : M.N) := fresh R (bitCode R b)

def e₀ (b : M.N) := init R (dep R (ax R b))
def e₁ (b : M.N) := bind R 2 (e₀ R b) (Fname R b)
def e₂ (b : M.N) := bind R 1 (e₁ R b) (iname R b)
def e₃ (b : M.N) := bind R 2 (e₂ R b) (Hname R b)
def e₄ (b : M.N) := bind R 1 (e₃ R b) (xname R b)

def topAt (x p : M.N) := neg R (allAt R 2 x (neg R p))

def solveCode (b : M.N) := topAt R (Fname R b) (allAt R 1 (iname R b)
  (imp R (code R (e₂ R b) (gate R)) (topAt R (Hname R b)
    (Con R (code R (e₃ R b) (past R)) (allAt R 1 (xname R b)
      (both R (code R (e₄ R b) (digit R)) (code R (e₄ R b) b)))))))

structure Spine (b : M.N) : Prop where
  cover : R5TranslateLow.cover R (dep R (ax R b)) (ax R b)
  checked : Checked R (e₀ R b) (ax R b)
  premise : Call R (e₀ R b) (pre R)
  row : Call R (e₂ R b) (gate R)
  history : Call R (e₃ R b) (past R)
  digit : Call R (e₄ R b) (digit R)
  matrix : Call R (e₄ R b) b
  equation : code R (e₀ R b) (ax R b) = imp R (code R (e₀ R b) (pre R)) (solveCode R b)

def Write (B F : Bool → Obj D) (y : Obj D) (i : M.N) (v z : Obj D) :=
  mem z (Pool.domain F) ∧ updates (Pool.change B F) false i y z ∧
    Pool.look F false z (natObj D i) v

variable {R} (T : Tags R A B V t) (H : Ground A.view) (F : Bool → Obj D) (g : Obj D)

def CARead (k : Kind) (b : M.N) (y : Obj D) :=
  let j := Tagged.KindIndex k
  let p := moved R false R.zero b
  let d := R.S (dep R p)
  let v := R.S d
  let q := code R (bind R j (init R d) v) p
  let J := if j=0 then omegaObj D else A.set
  ∃ Q : Obj D → Prop, (∃ o, mem o t ∧ Sub o J ∧ ∀ a, mem a J → (mem a o ↔ Q a)) ∧
    ∀ w, mem w (B false) → ∀ u, Write B F y R.zero w u →
    (j=0 → ∀ i z, Write B F u v (T.N i) z → (Q (natObj D i) ↔ Sat D g q z)) ∧
    (j=1 → ∀ x z, Write B F u v (T.X x) z → (Q x.val ↔ Sat D g q z))

def ClockRead (b : M.N) (y : Obj D) :=
  ∃ Q : Obj D → Obj D → Obj D → Prop,
    (∀ I E, Cut.Clock A H t I E → ∃ f, A.region t f ∧ ∀ i, A.view.upper i I →
      ∃ h, A.region t h ∧ RealClock.Restricts H I E f i h ∧ ∀ x,
        H.edge f i x ↔ Q h.val i.val x.val) ∧
    ∀ f, A.region t f → ∀ u, Write B F y (Fname R b) (T.Y f) u →
    ∀ i w, Write B F u (iname R b) (T.X i) w →
    ∀ h, A.region t h → ∀ v, Write B F w (Hname R b) (T.Y h) v →
    ∀ x z, Write B F v (xname R b) (T.X x) z →
      (Q h.val i.val x.val ↔ Sat D g (code R (e₄ R b) b) z)

def Pieces (b : M.N) (y : Obj D) :=
  Sat D g (code R (e₀ R b) (pre R)) y →
  ∃ I E, Cut.Clock A H t I E ∧
    ∀ f, A.region t f → ∀ u, Write B F y (Fname R b) (T.Y f) u →
    ∀ i w, Write B F u (iname R b) (T.X i) w → Sat D g (code R (e₂ R b) (gate R)) w →
      A.view.upper i I ∧ ∀ h, A.region t h → RealClock.Restricts H I E f i h →
        ∀ v, Write B F w (Hname R b) (T.Y h) v → Sat D g (code R (e₃ R b) (past R)) v ∧
        ∀ x z, Write B F v (xname R b) (T.X x) z →
          (Sat D g (code R (e₄ R b) (digit R)) z ↔ H.edge f i x)

def Guard (R : RawModel M.pred) (g : Obj D) (d p : M.N) (y : Obj D) :=
  Sat D g (ga R d (width R p)) y

def CAData (k : Kind) (b : M.N) :=
  let p := moved R false R.zero b
  ∀ y, mem y (Pool.domain F) → Guard R g (R.S (dep R p)) p y → CARead T F g k b y

def ClockData (b : M.N) :=
  ∀ y, mem y (Pool.domain F) → Guard R g (dep R (ax R b)) (ax R b) y →
    Pieces T H F g b y ∧ ClockRead T H F g b y

end R5NewClock.Proof.Low
