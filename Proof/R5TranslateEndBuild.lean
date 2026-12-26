import R5TranslateEndPosition

/-! 逐个构造子送入给定 I。原子程序的可读性只在 env 中有限多种号上要求。
    不要求任意内部公式已经可译，更不要求目标表存在。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateEnd
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy.ThreeSort.Arithmetic
open R5UpperTranslation R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))

abbrev Eligible (L : Layer V) := Obj V → Env L → Prop

def Eql (i j : N L) := R.pair (num R 0) (R.pair i j)
def Rel (k i j : N L) := R.pair (num R 1) (R.pair k (R.pair i j))

structure Local (I : Image L) (Q : Eligible L) (A : PositionAtom V) (u : ℕ → N L) : Prop where
  grow : ∀ {n m σ} i, Q n σ → Check.Succ (inL V) n m → Q m (push σ false i n)
  eq : ∀ {x n σ i j}, Q n σ → Syntax R x (Eql R i j) →
    ∃ f v, I (Eql R i j) n σ f ∧ Node (inL V) f n 0 v ∧ Graph.Pair (inL V) v (σ false i) (σ false j)
  rel : ∀ {x n σ i j} k, Q n σ → Syntax R x (Rel R (u k) i j) →
    ∃ f, I (Rel R (u k) i j) n σ f ∧ A n k (σ false i) (σ false j) f
  neg : ∀ {x n σ p g}, Q n σ → Syntax R x (neg R p) → I p n σ g →
    ∃ f, I (neg R p) n σ f ∧ Node (inL V) f n 2 g
  and : ∀ {x n σ p q g t}, Q n σ → Syntax R x (both R p q) → I p n σ g → I q n σ t →
    ∃ f v, I (both R p q) n σ f ∧ Node (inL V) f n 3 v ∧ Graph.Pair (inL V) v g t
  ex : ∀ {x n m σ i p g}, Q n σ → Syntax R x (ex R 5 i p) → Check.Succ (inL V) n m →
    I p m (push σ false i n) g → ∃ f, I (ex R 5 i p) n σ f ∧ Node (inL V) f n 4 g

variable {I : Image L} {Q : Eligible L} {A : PositionAtom V} {u : ℕ → N L}
    {n : Obj V} {σ : Env L} {x : N L}

theorem render (l : Local R I Q A u) (p : Formula) (v : p.firstOrder)
    (a : Syntax R x (encode R u p)) (t : FiniteOrd (inL V) n) (q : Q n σ) :
    ∃ f, I (encode R u p) n σ f ∧ RenderAt R A p n σ f := by
  induction p generalizing n σ with
  | eq i j =>
    obtain ⟨f,z,m,r,s⟩ := l.eq (i:=num R i) (j:=num R j) q a
    exact ⟨f,m,z,r,s⟩
  | rel k i j => exact l.rel (i:=num R i) (j:=num R j) k q a
  | neg p ih =>
    obtain ⟨g,e,w⟩ := ih v (a.child R (neg_child R a)) t q
    obtain ⟨f,m,r⟩ := l.neg q a e
    exact ⟨f,m,g,r,w⟩
  | and p b ih jh =>
    have z := and_child R a
    obtain ⟨g,e,w⟩ := ih v.1 (a.child R z.1) t q
    obtain ⟨k,j,y⟩ := jh v.2 (a.child R z.2) t q
    obtain ⟨f,o,m,r,s⟩ := l.and q a e j
    exact ⟨f,m,o,g,k,r,s,w,y⟩
  | ex i p ih =>
    obtain ⟨m,s,k⟩ := kp_finite_succ L.H.innerCore t
    obtain ⟨g,e,w⟩ := ih v (a.child R (ex_child R a)) k (l.grow (num R i) q s)
    obtain ⟨f,r,b⟩ := l.ex q a s e
    exact ⟨f,r,m,g,b,s,w⟩
  | mem | exSet => exact False.elim v

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem first (p : Formula) : (liftFormula p).firstOrder := by
  simp only [liftFormula,GapStudy.ThreeSort.Tagged.statement,Formula.imp,Formula.firstOrder,
    GapStudy.ThreeSort.Tagged.guards_first,GapStudy.ThreeSort.Tagged.code_first,and_self]

variable {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)

def initial : Env L := fun _ _ => J.n

def size := R.S (arity J)

theorem successor : Check.Succ (inL V) J.n (size R J).val :=
  R5UpperTruth.successor (arity J) _ ((R.succ_graph _ _).mpr rfl)

theorem start : FiniteOrd (inL V) (size R J).val ∧
    ∀ s i, Mem (inL V) (initial J s i) (size R J).val := by
  have a := successor R J
  obtain ⟨k,b,t⟩ := kp_finite_succ L.H.innerCore J.fin
  have e := L.H.innerCore.ext k (size R J).val fun x => (b x).trans (a x).symm
  exact ⟨e ▸ t,fun _ _ => (a _).mpr (.inr rfl)⟩

variable {h : N L} {pool T : Obj V}

structure Copy (h : N L) (pool T : Obj V) (I : Image L) (A : PositionAtom V)
    (b : Bool) (d : N L) (f : Obj V) : Prop where
  domain : R.left (R.right h) = Tag R b d
  code : lastProg.val R (R.right h) = source R b d (R.right (R.right h))
  row : stmt R h (top R h) = lastProg.val R (R.right h)
  occurs : Occurs R h (top R h) 2 (lastProg.val R (R.right h))
  inference : Rule R h (lastProg.val R (R.right h))
  ordinary : I (lastProg.val R (R.right h)) (size R J).val (initial J) f
  well : Well (inL V) f (size R J).val
  tree : RenderAt R A (liftFormula (template b))
    (size R J).val (initial J) f
  member : Mem (inL V) f pool
  key : Graph.Entry (inL V) T (R.pair (lastProg.val R (R.right h)) (size R J)).val f

theorem copy (ok : Strict R h) (lay : Layout R pool I) (r : Project R pool T I)
    (slot : Q (size R J).val (initial J))
    (localRules : ∀ b d, R.left (R.right h) = Tag R b d →
      Local R I Q A (env R d (R.right (R.right h)))) :
    ∃ b d f, Copy R J h pool T I A b d f := by
  obtain ⟨b,d,m,c⟩ := split_head R ok
  obtain ⟨x,w⟩ := last_syntax R ok.1
  rw [c] at w
  obtain ⟨f,v,t⟩ := render R (localRules b d m) _ (first (template b)) w (start R J).1 slot
  change I (source R b d (R.right (R.right h))) _ _ _ at v
  rw [← c] at v
  have e := (r _ _ _).mpr ⟨_,v⟩
  refine ⟨b,d,f,m,c,ok.1.last R,final_occurs R ok.1,?_,v,lay.well v,t,e.1,e.2⟩
  rw [c]
  exact rule R ok.1 ((ok.1.last R).trans c)

end
end R5TranslateEnd
