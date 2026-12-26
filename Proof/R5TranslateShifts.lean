import R5TranslateShiftsInduction

/-! 实际分配行的换槽证书。根处只把译本限制在包含常量前缀的元数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateShifts
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA R5TranslatePool R5AdmissibleModel R5UpperTranslation R5UpperKB
open R5TranslateRows (distCode Shifts)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {s : Bool} {x p q h i n : N L} {base a b : Obj V} {σ : Env L}

/-- 在阶段 1 的外层蕴涵中取后件，直接读回原行 x 和 c。 -/
theorem syntax_of_occurs (ok : Check R h) (o : Occurs R h i 1 (distCode R s x p q)) :
    Syntax R x q := by
  let last := fun z => R.right (R.right (R.right (R.right z)))
  let var := fun z => R.left (R.right (R.left (R.right (R.right z))))
  have xeq (t j y z) : var (imp R (ex R t j y) z) = j := by
    simp only [var,imp,neg,ex,R.right_pair,R.left_pair]
  have qeq (y z) : last (imp R y z) = z := by simp only [last,imp,neg,R.right_pair]
  obtain ⟨m,r⟩ := o
  have v := (ok.step R m).2.2.1
  rcases r with ⟨z,_⟩|⟨_,_,e,⟨z,_⟩|⟨_,w⟩⟩
  · contradiction
  · contradiction
  have c := congrArg last w
  simp only [distCode,qeq] at c
  rcases e.2.2 with ⟨_,_,u⟩|⟨_,_,u⟩ <;> rw [u] at c <;>
    have l := congrArg var c <;> have r := congrArg last c <;>
    simp only [xeq,qeq] at l r <;> rw [l,r] <;> exact v

variable {D : AtomRule (inL V)} (Q : Diagram R D)

theorem shift (t : Templates D base) (sub : Sub (inL V) base n.val) (syn : Syntax R x q)
    (fresh : ¬Free R s x q) (v : Q.I q n.val σ a) (w : Q.I q (R.S n).val (push σ s x n.val) b) :
    R5TruthScheme.Shift (inL V) n.val a b := by
  refine claim Q t sub syn (s:=s) ⟨fun _ z => z,R5TranslateRows.succ R n⟩ v w ?_
  intro j y
  unfold push
  split
  next e => exact .inr ⟨e.1,e.2,fresh⟩
  exact .inl (.inl ⟨Q.layout.slots v _ _,rfl⟩)

theorem of_templates (t : Templates D base) (ok : Check R h) :
    Shifts R h (fun k m τ f => Sub (inL V) base m ∧ Q.I k m τ f) := by
  intro i s x p q o fresh n σ a b v w
  exact shift Q t v.1 (syntax_of_occurs ok o) fresh v.2 w.2

open R5TranslateImp R5TranslateEnd
variable {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
    {d e : N L} (W : PoolFor J R d e)

theorem at_row (c : R5TranslateSymbols.Compatible R J d e) (ok : Check R h)
    (o : Occurs R h i 1 (distCode R s x p q)) (fresh : ¬Free R s x q)
    (sub : Sub (inL V) J.n n.val) (v : W.I q n.val σ a)
    (w : W.I q (R.S n).val (push σ s x n.val) b) : R5TruthScheme.Shift (inL V) n.val a b :=
  shift W (catalogue_templates J c) sub (syntax_of_occurs ok o) fresh v w

theorem shifts (c : R5TranslateSymbols.Compatible R J d e) (ok : Check R h) :
    Shifts R h (fun k m τ f => Sub (inL V) J.n m ∧ W.I k m τ f) :=
  of_templates W (catalogue_templates J c) ok

theorem shifts_of_correct {k : ℕ} (correct : Correct R k) (sh : Shared J (tests k d e))
    (ok : Check R h) : Shifts R h (fun p m τ f => Sub (inL V) J.n m ∧ W.I p m τ f) :=
  shifts J W (fun _ _ eq => same_atom J R correct sh eq) ok

theorem shifts_P (sh : Shared J (tests R5TranslateSymbols.fuel d e)) (ok : Check R h) :
    Shifts R h (fun p m τ f => Sub (inL V) J.n m ∧ W.I p m τ f) :=
  shifts J W (R5TranslateSymbols.compatible R J (R5TranslateSymbols.faithful R) sh) ok

end
end R5TranslateShifts
