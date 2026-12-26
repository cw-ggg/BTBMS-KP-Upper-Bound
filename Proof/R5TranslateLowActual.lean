import R5TranslateLowPieces
import R5TranslateFixedActual
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
namespace R5TranslateLow
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
open R5UpperTruth (Frame MemAt EqualTruth Both memAt_iff)
open R5TranslatePool (Diagram AtomRule Maps)
open R5TranslateRows (Decoder succ)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : Frame L} {G : L.M} {J : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q x y d w n : N L} {f g v : Obj V} {σ : Env L}
variable {s : Bool} {b i e : N L}
open GapStudy.ThreeSort (Low Full)
open R5UpperChecker (put emit)
local notation "World" => GapStudy.ThreeSort.Env
variable {ρ : World F.B.model} {j : ℕ} {u z : Obj V}
open R5TranslateEnd (mark neg_child and_child)
open R5TranslateSymbols (ruleFor Compatible)
open R5TranslateNumber (AtomAt Fuel)
open R5TranslateImp (Graphs tests)
open R5TranslateFixed (Placed catalogue_read)
open R5TranslatePool (entries)
open R5TranslateProgram (DiagramFor)

private def PartOf (R : RawModel (E L)) (z p : N L) := (∃x, Syntax R x p) ∧ p≤z

private theorem PartOf.down (a : PartOf R b p) (h : R5UpperTranslation.Child R p q) : PartOf R b q := by
  obtain ⟨⟨x,t⟩,m⟩ := a
  exact ⟨⟨x,t.child R h⟩,h.1.le.trans m⟩

private theorem PartOf.left (a : PartOf R b (Con R p q)) : PartOf R b p :=
  a.down (and_child R a.1.choose_spec).1

private theorem PartOf.split (a : PartOf R b (imp R p q)) : PartOf R b p ∧ PartOf R b q := by
  have t := a.down (neg_child R a.1.choose_spec)
  have k := t.down (and_child R t.1.choose_spec).2
  exact ⟨t.left,k.down (neg_child R k.1.choose_spec)⟩

private theorem PartOf.cast (a : PartOf R b p) (e : p=q) : PartOf R b q := e ▸ a

private theorem tag_code (R : RawModel (E L)) (k j : ℕ) :
    raw R (put (.and (.rel k 0 0) (.rel j 0 1))) =
      Con R (Rel R (R.S (num R k)) R.zero R.zero) (Rel R (R.S (num R j)) R.zero (R.S R.zero)) := rfl

private theorem first_code (h : Call R e (Rel R (R.S x) R.zero R.zero)) :
    code R e (Rel R (R.S x) R.zero R.zero) =
      Rel R (mark R x) (dest R 0 e R.zero) (dest R 0 e R.zero) := by
  obtain ⟨_,_,_,_,l⟩ := h.step
  have b' := l.2.1 (R.left_pair _ _)
  simp only [R5TranslateVerified.Rel,R.left_pair,R.right_pair] at b'
  exact b'.2.2 (R5TranslateEnd.S_ne R _)

/-- 在原行的实际译码中定位零号原子。 -/
theorem zero_part (h : Clock R b p) (syn : ∃x, Syntax R x p) :
    ∃ x y, Rel R (mark R (num R Raw.zeroIndex)) x y ≤ p := by
  obtain ⟨_,c,k,u,_⟩ := h
  rw [ax_eq] at c k u
  let a := moved R true R.zero b
  have sp := spine a c k
  have r : PartOf R p p := ⟨syn,le_rfl⟩
  have m := (((r.cast u).split.2.cast sp.equation).split.1.cast sp.premise.and.2.2).left
  have tag := tag_code R Raw.zeroIndex Raw.succIndex
  have t := sp.premise.and.1
  change Call R (e₀ R a) (raw R (put (.and (.rel Raw.zeroIndex 0 0) (.rel Raw.succIndex 0 1)))) at t
  rw [tag] at t
  have m' := ((m.cast (congrArg (code R (e₀ R a)) tag)).cast t.and.2.2).left
  exact ⟨_,_,(m'.cast (first_code t.and.1)).2⟩

def PredAt (L : Layer V) (j : ℕ) (x y : Obj V) :=
  ∃ a b : N L, a.val=x ∧ b.val=y ∧ E L j a b

theorem realizes (r : AtomAt J A (mark R (num R j)) (PredAt L j)) : Realizes J Q j := by
  intro m i l f v a b u mv sub len ea eb
  let x := L.nums F.Z a
  let y := L.nums F.Z b
  refine (r u mv sub len ea eb).trans (Iff.trans (b:=E L j x y) ?_ (F.original j x y).symm)
  constructor
  · rintro ⟨a',b',p,q,h⟩
    obtain rfl : a'=x := Subtype.ext p
    obtain rfl : b'=y := Subtype.ext q
    exact h
  exact fun h => ⟨_,_,rfl,rfl,h⟩

variable {C : Machine.Parts R5UpperChecker.checker} {h B₀ : N L} {r S t : Obj V} {flag : Bool}
    {W : DiagramFor J R (entries L r) h d}

/-- 原子目录没有单独保留零号。用原行子码的界和同一程序表的覆盖性补足。 -/
theorem clock_atoms (a : Placed J R C h B₀ r flag d W Y S t)
    (co : Compatible R J d (R.right (R.right h))) (l : i<R.S (top R h))
    (c : Clock R b (stmt R h i)) : ClockAtoms J W := by
  have syn := (((R5TranslateFixed.installed R C h).mp a.accepted).1.1.step R l).1
  obtain ⟨x,y,v⟩ := zero_part c ⟨_,syn⟩
  have z : R5TranslateNumber.Form.Atom R J (ruleFor J R (entries L r) d (R.right (R.right h))) C (num R Raw.zeroIndex) := a.view.covered _ (a.view.within.row l v)
  unfold R5TranslateNumber.Form.Atom R5TranslateNumber.runAt at z
  have eq := a.view.spec.five _ (.inr (.inl rfl))
  unfold R5TranslateNumber.Agrees at eq
  rw [eq] at z
  have ct (k) : AtomAt J (ruleFor J R (entries L r) d (R.right (R.right h))) (R5TranslateEnd.env R d (R.right (R.right h)) k) (R5TranslateEnd.labels F (tests (Fuel C) d (R.right (R.right h))) k) := catalogue_read (C:=C) co a.graphs k
  exact ⟨realizes (Q:=W) z,realizes (Q:=W) (ct 9),realizes (Q:=W) (ct 7),realizes (Q:=W) (ct 8)⟩
end
end R5TranslateLow
