import R5AdmissibleSemanticsBridge

/-! 外层的内部证明表。索引、元数、公式和赋值都是 U 中的对象。
推理用纯隶属语言的 ¬、∧、∃，带任意固定常量的赋值前缀。 -/
namespace R5AdmissibleSemantics
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth
variable {U : Type} {V : Relation U} {a d f n p q r t u v w x y : U}
  (H : Core V) (rowT : RowTest V a d t)

def Fits (V : Relation U) (a v n : U) :=
  (∀i, Mem V i n → ∃y, Mem V y a ∧ Graph.Entry V v i y) ∧
  (∀z, Mem V z v → ∃i, Mem V i n ∧ ∃y, Mem V y a ∧ Graph.Pair V z i y)

include rowT in
theorem fits_iff (m : Mem V v d) : Fits V a v n ↔ Graph.OnDomain V v n := by
  obtain ⟨_,_,g,k⟩ := (rowT.1.1 _).mp m
  constructor
  · rintro ⟨l,h⟩
    constructor
    · intro z u
      obtain ⟨i,b,y,_,s⟩ := h z u
      exact ⟨i,y,b,s⟩
    intro i b
    obtain ⟨y,_,s⟩ := l i b
    exact ⟨y,s,fun _ r => g.single r s⟩
  intro h
  constructor
  · intro i l
    obtain ⟨y,s,_⟩ := h.2 _ l
    exact ⟨y,k _ _ s,s⟩
  intro z u
  obtain ⟨i,y,b,s⟩ := h.1 z u
  exact ⟨i,b,y,k i y ⟨z,u,s⟩,s⟩

def TrueLine (V : Relation U) (a d t p n f : U) :=
  ∀v, Mem V v d → Sub V p v → Fits V a v n → Graph.Entry V t f v

def Imp (V : Relation U) (n f q r : U) :=
  ∃x y z, Node V f n 2 x ∧ Node V x n 3 y ∧ Graph.Pair V y q z ∧ Node V z n 2 r

def Gen (V : Relation U) (n f m q : U) :=
  ∃x y, Node V f n 2 x ∧ Node V x n 4 y ∧ Check.Succ V n m ∧ Node V y m 2 q

include H rowT

theorem node_iff {j : ℕ} (node : Node V f n j q) (wf : Well V f n)
    (mv : Mem V v d) (fv : Fits V a v n) :
    Graph.Entry V t f v ↔ At V a d t q v j :=
  (rowT.2.2 _ _ _ ⟨mv,(fits_iff rowT mv).mp fv,wf⟩).trans (kp_eval_iff H node)

theorem imp_iff (k : Imp V n f q r) (wq : Well V q n) (wr : Well V r n)
    (mv : Mem V v d) (fv : Fits V a v n) :
    Graph.Entry V t f v ↔ (Graph.Entry V t q v → Graph.Entry V t r v) := by
  obtain ⟨x,y,z,l,m,h,g⟩ := k
  have wz := kp_well_not H wr.root.1 g wr
  have wx := kp_well_and H wq.root.1 m h wq wz
  have wf := kp_well_not H wq.root.1 l wx
  have neg : Graph.Entry V t z v ↔ ¬Graph.Entry V t r v := node_iff H rowT g wz mv fv
  have conj : Graph.Entry V t x v ↔ Graph.Entry V t q v ∧ Graph.Entry V t z v :=
    (node_iff H rowT m wx mv fv).trans (conj_iff h)
  have outer : Graph.Entry V t f v ↔ ¬Graph.Entry V t x v := node_iff H rowT l wf mv fv
  rw [outer,conj,neg,not_and,not_not]

theorem generalize {m : U} (wf : Well V f n) (g : Gen V n f m q)
    (prev : TrueLine V a d t p m q) : TrueLine V a d t p n f := by
  obtain ⟨x,y,l,h,s,k⟩ := g
  intro v mv sub fv
  apply (node_iff H rowT l wf mv fv).mpr
  intro b
  have ex : SomeValue V a d t y v := at_node H rowT h b
  obtain ⟨z,w,_,mw,ap,u⟩ := ex
  have neg : ¬Graph.Entry V t q w := at_node H rowT k u
  have len := kp_push_length H rowT mw ((fits_iff rowT mv).mp fv) s ap
  exact neg (prev w mw (fun _ h => app_sub ap _ (sub _ h)) ((fits_iff rowT mw).mpr len))

/-- 三条经典蕴涵演算公理。代入的子式是内部码。 -/
def PropAx (V : Relation U) (n f : U) :=
  (∃a b x, Well V a n ∧ Well V b n ∧ Imp V n x b a ∧ Imp V n f a x) ∨
  (∃a b c bc abc ab ac z, Well V a n ∧ Well V b n ∧ Well V c n ∧
    Imp V n bc b c ∧ Imp V n abc a bc ∧ Imp V n ab a b ∧ Imp V n ac a c ∧
    Imp V n z ab ac ∧ Imp V n f abc z) ∨
  (∃a b na nb x y, Well V a n ∧ Well V b n ∧ Node V na n 2 a ∧ Node V nb n 2 b ∧
    Imp V n x nb na ∧ Imp V n y a b ∧ Imp V n f x y)

omit rowT in
theorem imp_build (k : Imp V n f q r) (wq : Well V q n) (wr : Well V r n) : Well V f n := by
  obtain ⟨_,_,_,l,m,h,g⟩ := k
  exact kp_well_not H wq.root.1 l
    (kp_well_and H wq.root.1 m h wq (kp_well_not H wr.root.1 g wr))

theorem prop_valid (h : PropAx V n f) : TrueLine V a d t p n f := by
  intro v m _ l
  rcases h with ⟨A,B,x,u,w,e,g⟩|⟨A,B,C,bc,abc,ab,ac,z,u,w,j,e₁,e₂,e₃,e₄,e₅,e₆⟩|
    ⟨A,B,na,nb,x,y,u,w,ka,kb,e₁,e₂,e₃⟩
  · rw [imp_iff H rowT g u (imp_build H e w u) m l,imp_iff H rowT e w u m l]
    exact fun a _ => a
  · have b₀ := imp_build H e₁ w j
    have x₀ := imp_build H e₃ u w
    have y₀ := imp_build H e₄ u j
    rw [imp_iff H rowT e₆ (imp_build H e₂ u b₀) (imp_build H e₅ x₀ y₀) m l,
      imp_iff H rowT e₂ u b₀ m l,imp_iff H rowT e₁ w j m l,imp_iff H rowT e₅ x₀ y₀ m l,
      imp_iff H rowT e₃ u w m l,imp_iff H rowT e₄ u j m l]
    exact fun abc ab a => abc a (ab a)
  have an := kp_well_not H u.root.1 ka u
  have bn := kp_well_not H w.root.1 kb w
  have r₁ : Graph.Entry V t na v ↔ ¬Graph.Entry V t A v := node_iff H rowT ka an m l
  have r₂ : Graph.Entry V t nb v ↔ ¬Graph.Entry V t B v := node_iff H rowT kb bn m l
  rw [imp_iff H rowT e₃ (imp_build H e₁ bn an) (imp_build H e₂ u w) m l,
    imp_iff H rowT e₁ bn an m l,imp_iff H rowT e₂ u w m l,r₁,r₂]
  exact fun h a => Classical.byContradiction fun nb => h nb a

/-- 同一行的元数、句法码由两个内部图给出，pool 界定本证明所用的公式。 -/
structure Tape (U : Type) where
  pool : U
  arity : U
  lines : U
  length : U

def Tape.At (P : Tape U) (V : Relation U) (ω i n f : U) :=
  Mem V i P.length ∧ Mem V n ω ∧ Mem V f P.pool ∧
    Graph.Entry V P.arity i n ∧ Graph.Entry V P.lines i f

def Tape.Prior (P : Tape U) (V : Relation U) (ω i n f : U) :=
  ∃j, Mem V j i ∧ P.At V ω j n f

/-- `Ax` 指叶实例的句法类，由应用方选择。推理证书不包含真值。 -/
def Tape.Checked (P : Tape U) (V : Relation U) (ω : U) (Ax : U → U → Prop) :=
  Mem V P.length ω ∧ ∀i n f, P.At V ω i n f → Well V f n ∧
    (PropAx V n f ∨ Ax n f ∨
    (∃q r, P.Prior V ω i n q ∧ P.Prior V ω i n r ∧ Imp V n r q f) ∨
    (∃m q, P.Prior V ω i m q ∧ Gen V n f m q))

variable [Nonempty U] {Ax : U → U → Prop} {P : Tape U}

def GoodAt (V : Relation U) (ω a d t p : U) (P : Tape U) (i : U) :=
  ∀n, Mem V n ω → ∀f, Mem V f P.pool → Mem V i P.length →
    Graph.Entry V P.arity i n → Graph.Entry V P.lines i f → TrueLine V a d t p n f

/-- 在外层 KP 内对证明行号作集合归纳。无需证明长度是外部标准数。 -/
theorem sound (check : P.Checked V H.omega Ax)
    (leaves : ∀n f, Ax n f → Well V f n → TrueLine V a d t p n f)
    {i : U} (line : P.At V H.omega i n f) : TrueLine V a d t p n f := by
  have small : Def V {id} (GoodAt V H.omega a d t p P) := by
    unfold GoodAt TrueLine Fits GapStudy.Separation.Sub
    kp_form
  have all : ∀j, GoodAt V H.omega a d t p P j := by
    refine H.kp.induction (.small small) ?_
    intro j ih m mω u pool pos ar recd
    have prev {l v} (r : P.Prior V H.omega j l v) : Well V v l ∧ TrueLine V a d t p l v := by
      obtain ⟨z,zj,h⟩ := r
      exact ⟨(check.2 z l v h).1,ih z zj l h.2.1 v h.2.2.1 h.1 h.2.2.2.1 h.2.2.2.2⟩
    obtain ⟨wf,h⟩ := check.2 j m u ⟨pos,mω,pool,ar,recd⟩
    rcases h with h|h|⟨q,r,hq,hr,imp⟩|⟨l,q,hq,g⟩
    · exact prop_valid H rowT h
    · exact leaves m u h wf
    · intro v mv sv fv
      exact (imp_iff H rowT imp (prev hq).1 wf mv fv).mp
        ((prev hr).2 v mv sv fv) ((prev hq).2 v mv sv fv)
    exact generalize H rowT wf g (prev hq).2
  exact all i n line.2.1 f line.2.2.1 line.1 line.2.2.2.1 line.2.2.2.2

/-- 末句 ¬∃r body(r) 排除任何可将见证转成 body 真值的下降列。
`reads` 只需正向，从候选下降列得到体公式的真值。 -/
theorem no_descent (check : P.Checked V H.omega Ax)
    (leaves : ∀n f, Ax n f → Well V f n → TrueLine V a d t p n f)
    {i R : U} (line : P.At V H.omega i n f) (head : Node V f n 2 q) (ex : Node V q n 4 r)
    (mv : Mem V v d) (sub : Sub V p v) (fv : Fits V a v n) (reals : Sub V R a)
    (Desc : U → Prop) (reads : ∀x, Mem V x R → Desc x → ∀w, Mem V w d → Val.Append V v x w →
      Graph.Entry V t r w) : ¬∃x, Mem V x R ∧ Desc x := by
  have tr := sound H rowT check leaves line v mv sub fv
  have neg : ¬Graph.Entry V t q v := at_node H rowT head tr
  obtain ⟨_,pool,mem,tree⟩ := (check.2 i n f line).1
  have child : Child V pool n q := (tree f mem).kp_args H head
  rintro ⟨x,m,h⟩
  obtain ⟨w,l,k⟩ := rowT.1.2.2 _ mv x (reals x m)
  exact neg ((node_iff H rowT ex (child.well tree) mv fv).mpr
    (show SomeValue V a d t r v from ⟨x,w,reals x m,l,k,reads x m h w l k⟩))

end R5AdmissibleSemantics
