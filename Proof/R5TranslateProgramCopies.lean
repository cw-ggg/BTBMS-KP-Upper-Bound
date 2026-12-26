import R5TranslateProgramRestrict

/-! 投影只抹去环境。同环境内唯一，不对整个键强求单值。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateProgram
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateEnd R5TranslateImp R5TranslatePool
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open R5AdmissibleModel R5AdmissibleSemantics
open R5TranslateRows (Read Decoder Shifts Expand Axioms cap width ValidAt Inputs)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {D : AtomRule (inL V)} (Q : Diagram R D) {T S q f : Obj V} {b : Bool} {d h : N L}

/-- 十个位置即使不重号也不能给出全符号供应。 -/
theorem missing (R : RawModel (E L)) (u : ℕ → N L) (C : Catalogue L J.n) :
    ∃ a : N L, ∀ n i j f, ¬ (C.rule u).read n a.val i j f := by
  have step (x : N L) : x < R.S x := by rw [R.s]; exact R.M.lt_next _
  have bound (k : ℕ) : ∃ z, ∀ i ≤ k, u i < z := by
    induction k with
    | zero => exact ⟨R.S (u 0),by intro i h; rw [Nat.eq_zero_of_le_zero h]; exact step _⟩
    | succ k ih =>
      obtain ⟨z,y⟩ := ih
      refine ⟨max z (R.S (u (k+1))),fun i e => ?_⟩
      rcases Nat.eq_or_lt_of_le e with rfl|l
      · exact (step _).trans_le (le_max_right _ _)
      exact (y i (Nat.le_of_lt_succ l)).trans_le (le_max_left _ _)
  obtain ⟨a,v⟩ := bound 9
  refine ⟨a,?_⟩
  rintro _ _ _ _ ⟨k,l,e,_⟩
  exact (v k l).ne (Subtype.ext e.symm)

theorem finite_not_total (R : RawModel (E L)) (d e : N L) :
    ¬ Supplies ((catalogue J).rule (env R d e)) J.n L := by
  intro s
  obtain ⟨a,o⟩ := missing J R (env R d e) (catalogue J)
  obtain ⟨_,_,k⟩ := s J.n J.fin (fun _ t => t) a.val a.property _ _ (J.slots 0) (J.slots 0)
  exact o _ _ _ _ k

/-- 在所需任意换槽环境中，译本与受限投影共享同一个公式。 -/
theorem push_copy (u : Decoder R Q.d T Q.I) (s : Restricts J Q T S) (all : Supplies D J.n L)
    {n p x : N L} {σ : Env L} {A B : Obj V} (m : Sub (inL V) J.n n.val) (z : Maps L n.val A B σ)
    (w : Syntax R x p) (b : Bool) (i : N L) :
    ∃! g, I J Q p (R.S n).val (push σ b i n.val) g ∧ Read R Q.d S p (R.S n) g := by
  have c := R5TranslateRows.succ R n
  have sub : Sub (inL V) J.n (R.S n).val := fun x t => (c x).mpr (.inl (m x t))
  have y : Mem (inL V) (if b then B else A) L.c := by
    split
    · exact z.snd.mem
    exact z.fst.mem
  obtain ⟨C,a,e⟩ := R5TranslatePool.swap L y i z.fin
  obtain ⟨g,v⟩ := Q.total all sub (z.change c b i a e) w
  have g' : I J Q p (R.S n).val (push σ b i n.val) g := ⟨sub,⟨x,w⟩,_,_,z.change c b i a e,v⟩
  have dec := decoder J Q u s
  exact ⟨g,⟨g',(dec.read _ _ _).mpr ⟨_,g'⟩⟩,fun _ l => dec.single l.1 g'⟩

end
end R5TranslateProgram
