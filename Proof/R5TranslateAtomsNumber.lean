import R5TranslateAtomsBound
import R5TranslateNumber

/-! 固定数值模式与内部参数骨架逐节点取得真实原子，保留数学运行方程的独立条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateAtoms
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse Truth
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5AdmissibleSemantics
open R5TranslateImp
open R5TranslateSymbols (P fuel)
open R5TranslateRows (add plus_step plus_zero)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
open R5TranslatePool (entries)
open R5TranslateProgram (Data DiagramFor OpenLeaf I)
open R5TranslateVerified (T Linked Number Plain Matrix)
open R5TranslateNumber (Form Used Outside Laws Local MatrixRead Arithmetic Other)
open R5TranslateLeaves (X Y Body)
open R5TranslateRows (Axioms ValidAt budget rank cap width children)
open OneY.PairPTO.ACA.Second

noncomputable def ceiling : Formula → ℕ
  | .eq _ _ | .mem _ _ => 0
  | .rel k _ _ => k
  | .neg p | .ex _ p | .exSet _ p => ceiling p
  | .and p q => max (ceiling p) (ceiling q)

def basics := max (ceiling (liftF PA.axiomPair)) (ceiling (inductionOn lessIndex))

variable {R J} {r : Obj V} {b h d i z x : N L}

theorem Routing.fixed (a : Routing J R b r) (p : Formula) (l : num R (ceiling p)<b) :
    Used J R (entries L r) h d z (Form.fixed p) := by
  induction p with
  | eq | mem => exact trivial
  | rel k _ _ => exact fun _ => a.read l
  | neg _ ih | ex _ _ ih | exSet _ _ ih => exact ih l
  | and p q ih jh =>
    exact ⟨ih (((R5TranslateRows.num_lt R).monotone (le_max_left _ _)).trans_lt l),
      jh (((R5TranslateRows.num_lt R).monotone (le_max_right _ _)).trans_lt l)⟩

theorem Routing.uses (a : Routing J R b r) (p : R5TranslateNumber.Form) (s : Syntax R x (p.code.eval R z))
    (l : ∀t, t≤p.code.eval R z → R.left (R.right t)<b) : Used J R (entries L r) h d z p := by
  induction p with
  | eqn | mem => exact trivial
  | rel k u v =>
    have m := l _ le_rfl
    simp only [Form.code,T.rel,T.eval,R.left_pair,R.right_pair] at m
    exact fun _ => a.read m
  | flex k u v =>
    have m := l _ le_rfl
    simp only [Form.code,T.eval,R.left_pair,R.right_pair] at m
    exact fun _ => a.read m
  | nt p ih =>
    change Syntax R x (neg R (p.code.eval R z)) at s
    have c := (children s).1 (R.left_pair _ _)
    rw [neg,R.right_pair] at c
    exact ih (s.child R c) fun _ m => l _ (m.trans c.1.le)
  | con p q ih jh =>
    change Syntax R x (R5TranslateVerified.Con R (p.code.eval R z) (q.code.eval R z)) at s
    have c := (children s).2.1 (R.left_pair _ _)
    simp only [R5TranslateVerified.Con,R.left_pair,R.right_pair] at c
    exact ⟨ih (s.child R c.1) (fun _ m => l _ (m.trans c.1.1.le)),
      jh (s.child R c.2) (fun _ m => l _ (m.trans c.2.1.le))⟩
  | ex t y p ih =>
    cases t
    · change Syntax R x (ex R 5 (y.eval R z) (p.code.eval R z)) at s
      have c := (children s).2.2 (.inl (R.left_pair _ _))
      simp only [ex,R.right_pair] at c
      exact ih (s.child R c) fun _ m => l _ (m.trans c.1.le)
    change Syntax R x (ex R 6 (y.eval R z) (p.code.eval R z)) at s
    have c := (children s).2.2 (.inr (R.left_pair _ _))
    simp only [ex,R.right_pair] at c
    exact ih (s.child R c) fun _ m => l _ (m.trans c.1.le)

variable {flag : Bool} {Q : DiagramFor J R (entries L r) h d}

/-- 不含原子读值假设。动态定律只对真实 `Linked` 行所需的程序对要求。 -/
structure MathAt (J : F.Context G) (R : RawModel (E L)) (h d : N L) {r : Obj V}
    (Q : DiagramFor J R (entries L r) h d) (u : N L) : Prop where
  raw : ∀ z, z < X R u → X R u = R.S z → Plain R (R.left z) → Plain R (R.right z) →
    Linked R (T.eval R T.sentence z) (R.left u) → Laws R P (R.left z) (R.right z)
  matrix : Matrix R (Y R u) (Body R u) → Linked R (T.eval R T.compSchema (R.right u)) (R.left u) →
    MatrixRead J Q (Y R u) (Body R u) ∨ ∃ (z : N L) (p : R5TranslateNumber.Form), Body R u=p.code.eval R z

theorem Routing.local_data (a : Routing J R b r) (u : Within R h b) (c : num R basics < b)
    (D : Data J R R5TranslateProgram.program h flag d) (l : i<R.S (top R h))
    (m : MathAt J R h d Q (slot R h i)) : Local J R (entries L r) h d Q (slot R h i) := by
  have low := (R5TranslateRows.num_lt R).monotone
  refine ⟨fun _ _ _ => a.fixed _ ((low (le_max_left _ _)).trans_lt c),?_,
    fun _ _ => a.fixed _ ((low (le_max_right _ _)).trans_lt c),?_⟩
  · intro z lt x j k q
    refine ⟨m.raw z lt x j k q,a.uses (x:=R.zero) _ ?_ ?_⟩
    · rw [Form.sentence_code]; exact q.2.1
    rw [Form.sentence_code]
    exact u i l _ (.inr (.inr (.inr (.inr (.inr ⟨z,lt,rfl⟩)))))
  intro t w
  rcases m.matrix t w with v|⟨z,p,e⟩
  · exact v
  apply R5TranslateNumber.matrix D a.rules.2.1 t z p _ e
  apply a.uses (x:=Y R (slot R h i))
  · rw [← e]; exact t.2.2.1
  rw [← e]
  exact u i l _ (.inr (.inr (.inr (.inr (.inl rfl)))))

structure Remaining (J : F.Context G) (R : RawModel (E L)) (h d : N L) {r : Obj V}
    (Q : DiagramFor J R (entries L r) h d) : Prop where
  arithmetic : Arithmetic R
  number : ∀i, i < R.S (top R h) → OpenLeaf R h i → Number R (slot R h i) →
    MathAt J R h d Q (slot R h i)
  other : ∃e, ValidAt J e ∧ ∀ i, i < R.S (top R h) → OpenLeaf R h i → Other R (slot R h i) →
    ∀ (n : N L) σ f, budget R (R5TranslateRows.cap R h (width J R)) (rank R i 2) n →
    I J Q (stmt R h i) n.val σ f → PropAx (inL V) n.val f ∨ J.Leaf n.val f ∨ e n.val f

theorem Routing.axioms (a : Routing J R b r) (u : Within R h b) (c : num R basics < b)
    (D : Data J R R5TranslateProgram.program h flag d) (m : Remaining J R h d Q) :
    ∃e, Axioms R h (R5TranslateRows.cap R h (width J R)) (I J Q)
      (fun n f => J.Leaf n f ∨ e n f) ∧ ValidAt J e := by
  obtain ⟨e,v,g⟩ := m.other
  exact R5TranslateNumber.placed D a.rules.2.1 (R5TranslateNumber.rest D m.arithmetic
    (fun i l p y => a.local_data u c D l (m.number i l p y)) v g)

end
end R5TranslateAtoms
