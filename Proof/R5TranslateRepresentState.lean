import R5TranslateRepresentLocal
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5TranslateRepresent
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics R5TranslateLow
open R5UpperTruth (Frame MemAt memAt_iff)
open R5TranslatePool (Diagram AtomRule Maps entries)
open R5TranslateRows (Decoder succ)
open R5TranslateSymbols (ruleFor)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : Frame L} {G : L.M} {J : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {b i e p q x y n u o : N L} {a d t f g v w r : Obj V} {σ τ : Env L} {s : Bool}
open R5TranslateLogic (binary)
open Raw (PR PRPred Func)
open R5TranslateRows (pr_add add)

section
variable {α : Type} [LinearOrder α] [_root_.Zero α] {W : ℕ → α → α → Prop} (M : RawModel W)

/-- `z` 的三个分量依次为原子树、数绑定深度、目标栈。 -/
def part (s : Bool) (z : α) := moved M s (M.left (M.right z)) (M.left z)
def stack (z : α) := M.right (M.right z)
def clear (j : ℕ) (e p : α) := ∀ i, i < width M p → M.S (dep M p) < dest M j e i

def Live (s : Bool) (z h : α) :=
  let b := M.left h
  let n := M.left (M.right h)
  let l := M.right (M.right h)
  let p := M.left z
  let i := M.left (M.right z)
  let e := stack M z
  let q := part M s z
  Trace M s b ∧ Syntax M M.zero p ∧ p ≤ b ∧ add M i p ≤ b ∧ Syntax M M.zero q ∧
    q < n ∧ R5TranslateLow.Fits M l e q ∧ R5TranslateLow.Forest M l n ∧
    clear M 0 e q ∧ clear M 1 e q ∧ clear M 2 e q

def Uses (s : Bool) (j : ℕ) (needed : Bool) (z x : α) :=
  ∃ i, i < width M (part M s z) ∧ dest M j (stack M z) i = x ∧
    (needed = true → j = 2 → s = true → i = M.zero ∨ num M 3 < i)

variable {l m : Func}
theorem pr_part (s : Bool) (h : PR l) : PR (fun r z => part r s (l r z)) :=
  pr_moved s h.right.left h.left

theorem pr_clear (j : ℕ) (e : PR l) (q : PR m) : PRPred (fun r z => clear r j (l r z) (m r z)) := by
  have h := ((heightP.pr.comp q).succ.comp PR.id.left).lt (pr_dest j (e.comp PR.id.left) PR.id.right)
  refine (h.allBound (spanP.pr.comp q)).of_iff ?_
  intro N _ _ V r x
  simp only [clear,R5TranslateLow.width,dep,r.left_pair,r.right_pair]

theorem pr_live (s : Bool) : PRPred (fun r z => Live r s (r.left z) (r.right z)) := by
  have b := PR.id.right.left
  have n := PR.id.right.right.left
  have l := PR.id.right.right.right
  have p := PR.id.left.left
  have e := PR.id.left.right.right
  have q := pr_part s PR.id.left
  have a := pr_add PR.id.left.right.left p
  have h := (pr_clear 0 e q).and ((pr_clear 1 e q).and (pr_clear 2 e q))
  have t := (pr_syntax PR.zero q).and ((q.lt n).and ((R5TranslateLow.pr_fits l e q).and
    ((R5TranslateLow.pr_forest l n).and h)))
  refine ((pr_trace s b).and ((pr_syntax PR.zero p).and ((b.lt p).neg.and ((b.lt a).neg.and t)))).of_iff ?_
  intro N _ _ V r x
  simp only [Live,stack,not_lt]

theorem pr_uses (s : Bool) (j : ℕ) (needed : Bool) :
    PRPred (fun r z => Uses r s j needed (r.left z) (r.right z)) := by
  have h := (pr_dest j PR.id.left.left.right.right PR.id.right).eq PR.id.left.right
  have ok := (PR.id.right.eq PR.zero).or ((pr_num 3).lt PR.id.right)
  have w := spanP.pr.comp (pr_part s PR.id.left)
  by_cases u : needed=true ∧ j=2 ∧ s=true
  · refine ((h.and ok).exBound w).of_iff ?_
    intro N _ _ V r x
    simp only [Uses,stack,R5TranslateLow.width,r.left_pair,r.right_pair,u.1,u.2.1,u.2.2,forall_const]
  refine (h.exBound w).of_iff ?_
  intro N _ _ V r x
  simp only [Uses,stack,R5TranslateLow.width,r.left_pair,r.right_pair]
  exact exists_congr fun _ => and_congr_right fun _ =>
    (and_iff_left (fun m j s => (u ⟨m,j,s⟩).elim)).symm
end

/-- 这些图仅编码数值的原始递归运算和语法检查。 -/
structure Index (R : RawModel (E L)) (s : Bool) where
  live : Obj V
  out : Obj V
  uses : ℕ → Bool → Obj V
  valid : Obj V
  live_iff : ∀ z h : N L, Graph.Entry (inL V) live z.val h.val ↔ Live R s z h
  out_iff : GraphOf L (fun z => code R (stack R z) (part R s z)) out
  uses_iff : ∀ j b, ∀ z x : N L, Graph.Entry (inL V) (uses j b) z.val x.val ↔ Uses R s j b z x
  valid_iff : ∀ k : N L, Mem (inL V) k.val valid ↔ ∃ x, Syntax R x k

theorem index (R : RawModel (E L)) (s : Bool) : Nonempty (Index R s) := by
  obtain ⟨l,h⟩ := binary R (pr_live s)
  obtain ⟨c,a⟩ := slice L R (pr_code' Raw.PR.id.right.right.right (pr_part s Raw.PR.id.right)) R.zero
  obtain ⟨v,u⟩ := R5TranslatePool.valid_set R
  have get (j b) : ∃ g, ∀ z x : N L, Graph.Entry (inL V) g z.val x.val ↔ Uses R s j b z x := by
    obtain ⟨g,w⟩ := binary R (pr_uses s j b)
    exact ⟨g,by simpa only [R.left_pair,R.right_pair] using w⟩
  choose g w using get
  refine ⟨⟨l,c,g,v,?_,?_,w,u⟩⟩
  · simpa only [R.left_pair,R.right_pair] using h
  simpa only [R5UpperTranslation.GraphOf,stack,R.right_pair] using a
end
end R5TranslateRepresent
