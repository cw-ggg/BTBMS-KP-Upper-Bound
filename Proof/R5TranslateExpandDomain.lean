import R5TranslateExpandHead
import R5TranslateEndBuild
import R5TranslatePool
import R5TranslateRows

/-! 保留原图和同一双环境，剔除容不下常量前缀的元数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5TranslateExpand
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslatePool
open R5TranslateRows (Expand cap width budget rank)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} [LinearOrder (N L)]
    [_root_.Zero (N L)] {R : RawModel (E L)} {D : AtomRule (inL V)}
    (Q : Diagram R D) (base : Obj V)

def admitted : Image L := fun p n σ f => Sub (inL V) base n ∧ Q.I p n σ f

variable {base} {h C i k n : N L} {a : ℕ} {σ : Env L}

/-- 固定元数与双环境的可译性恰由这三项刻画，无需模型外的树深界。 -/
theorem domain (s : Supplies D base L) {m : Obj V} :
    (∃ f, admitted Q base k m σ f) ↔
    Sub (inL V) base m ∧ (∃ x, Syntax R x k) ∧ ∃ A B, Maps L m A B σ := by
  constructor
  · rintro ⟨_,l,w,A,B,v,_⟩
    exact ⟨l,w,A,B,v⟩
  rintro ⟨l,⟨x,w⟩,A,B,v⟩
  obtain ⟨f,e⟩ := Q.total s l v w
  exact ⟨f,l,⟨x,w⟩,A,B,v,e⟩

theorem occurrence (s : Supplies D base L) (one : Single D) (ok : Check R h) (v : Needed R h)
    (o : Occurs R h i a k) (l : Sub (inL V) base n.val) {A B : Obj V} (z : Maps L n.val A B σ) :
    ∃! f, admitted Q base k n.val σ f := by
  obtain ⟨_,w⟩ := occurs_syntax R ok v o
  obtain ⟨f,t,e⟩ := Q.fixed s one l z w
  exact ⟨f,⟨l,t⟩,fun _ j => e _ j.2⟩

/-- 无需单值性即可向前扩张。同一 n 和同一对内部槽图直接传给总性引理。 -/
theorem expand (s : Supplies D base L) (ok : Check R h) (v : Needed R h) :
    Expand R h C (admitted Q base) := by
  rintro i a b p o n σ _ _ ⟨l,_,A,B,z,_⟩
  exact (domain Q s).mpr ⟨l,occurs_syntax R ok v o,A,B,z⟩

/-- 预算内确有后件可用，故不能用低元数空位掩盖缺失的分配式语法。 -/
theorem expand_iff {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
    (s : Supplies D J.n L) (ok : Check R h) :
    Expand R h (cap R h (width J R)) (admitted Q J.n) ↔ Needed R h := by
  refine ⟨?_,expand Q s ok⟩
  intro ex i q g m e
  have o : Occurs R h i 1 (imp R g (stmt R h i)) := ⟨m,.inr ⟨q,g,e,.inr ⟨rfl,rfl⟩⟩⟩
  have le : i ≤ top R h := by rw [R.s] at m; exact R.M.lt_next_iff.mp m
  have lt : rank R i 1 < rank R (top R h) 2 := by
    apply R5TranslateRows.earlier_rank R o
    exact (lt_or_eq_of_le le).imp_right fun u => ⟨u,by decide⟩
  have b : budget R (cap R h (width J R)) (rank R i 1) (width J R) :=
    R5TranslateRows.plus_mono R _ lt.le
  have t := R5TranslateEnd.start R J
  obtain ⟨A,z⟩ := Maps.constant L t.1 (v:=J.n) (t.2 false h)
  have sub : Sub (inL V) J.n (width J R).val := fun _ u => (R5TranslateEnd.successor R J _).mpr (.inl u)
  obtain ⟨f,l⟩ := (domain Q s (k:=stmt R h i)).mpr ⟨sub,⟨_,(ok.step R m).1⟩,A,A,z⟩
  obtain ⟨_,j⟩ := ex i 1 g _ o _ _ f b l
  exact j.2.1

end
end R5TranslateExpand
