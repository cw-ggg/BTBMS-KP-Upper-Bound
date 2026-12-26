import R5TranslateRepresentStep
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
variable (D : Decoder R Q.d Y Q.I) (T : Tags J Q) (tr : Head.Trans (inL V) a)
    (row : RowTest (inL V) a d t)

include D row in
theorem negative (h : Reads J Q s d t p) : Reads J Q s d t (neg R p) := by
  intro e n σ τ v f w g rr sv img mw lw pw slots
  obtain ⟨_,_,_,_,k⟩ := rr.call.step
  have l := k.2.2.2.1 (R.left_pair _ _)
  simp only [neg,R.right_pair] at l
  rw [rr.call.neg.2] at img
  obtain ⟨_,r,z⟩ := rr.negative D
  obtain ⟨_,m,i⟩ := D.neg img
  exact (node_iff L.H.innerCore row m (D.well img) mw ((fits_iff row mw).mpr lw)).trans
    ((not_congr (h r sv i mw lw pw (slots.narrow l.2.2.1.symm.le))).trans z.symm)

include D row in
theorem conjunction (h : Reads J Q s d t p) (j : Reads J Q s d t q) : Reads J Q s d t (Con R p q) := by
  intro e n σ τ v f w g rr sv img mw lw pw slots
  obtain ⟨_,_,_,_,k⟩ := rr.call.step
  have l := k.2.2.2.2.1 (R.left_pair _ _)
  simp only [Con,R.right_pair,R.left_pair] at l
  obtain ⟨m,b⟩ := bounds l.2.2.2.1
  rw [rr.call.and.2.2] at img
  obtain ⟨_,_,r,c,z⟩ := rr.conjunction D
  obtain ⟨_,_,_,k,pair,i,o⟩ := D.and img
  exact (node_iff L.H.innerCore row k (D.well img) mw ((fits_iff row mw).mpr lw)).trans
    ((conj_iff pair).trans ((and_congr (h r sv i mw lw pw (slots.narrow m))
      (j c sv o mw lw pw (slots.narrow b))).trans z.symm))

theorem Slots.read {j : ℕ} {X : Obj V} (k : Slots R s e p τ σ w v)
    (lv : Graph.OnDomain (inL V) v n.val) (hj : j ≤ 2) (h : x < width R p)
    (use : j = 2 → s = true → x = R.zero ∨ num R 3 < x)
    (r : Graph.Entry (inL V) v (σ false (dest R j e x)) X) :
    Graph.Entry (inL V) w (τ false (dest R j e x)) X := by
  obtain ⟨_,m,a⟩ := k _ hj _ h use
  exact lv.single a r ▸ m

include row in
theorem equal : Reads J Q s d t (Eqn R x y) := by
  intro e n σ τ v f w g rr _ img mw lw _ slots
  obtain ⟨_,_,_,_,k⟩ := rr.call.step
  have l := k.1 (R.left_pair _ _)
  simp only [Eqn,R.right_pair,R.left_pair] at l
  obtain ⟨m,b⟩ := inside l.1.2
  obtain ⟨_,_,c,_,z,_,eq⟩ := rr.equal
  unfold Eqn at img
  rw [l.2] at img
  obtain ⟨_,h,pair⟩ := Q.layout.atom false img (R.left_pair _ _)
  simp only [R.left_pair,R.right_pair] at pair
  exact (node_iff L.H.innerCore row h (Q.layout.well img) mw ((fits_iff row mw).mpr lw)).trans
    ((atom_iff false pair lw (slots.read rr.length (by decide) m (by simp) c)
      (slots.read rr.length (by decide) b (by simp) z)).trans eq.symm)

include T row in
theorem member : Reads J Q s d t (R.pair (num R 2) (R.pair x y)) := by
  intro e n σ τ v f w g rr _ img mw lw _ slots
  obtain ⟨_,_,_,_,k⟩ := rr.call.step
  have l := k.2.2.1 (R.left_pair _ _)
  simp only [R.right_pair,R.left_pair] at l
  obtain ⟨m,b⟩ := inside l.1.2
  obtain ⟨_,_,c,_,z,_,eq⟩ := rr.member T
  rw [l.2] at img
  exact (memAt_iff L.H.innerCore row (T.bel 3 (.inl rfl) img) mw lw
    (slots.read rr.length (by decide) m (by simp) c)
    (slots.read rr.length (by decide) b (by simp) z)).2.trans eq.symm

include T row in
theorem element (hy : s=true → y=R.zero ∨ num R 3 < y) : Reads J Q s d t (Rel R R.zero x y) := by
  intro e n σ τ v f w g rr _ img mw lw _ slots
  obtain ⟨_,_,_,_,k⟩ := rr.call.step
  have l := k.2.1 (R.left_pair _ _)
  simp only [R5TranslateVerified.Rel,R.right_pair,R.left_pair] at l
  obtain ⟨m,b⟩ := inside l.1.2
  obtain ⟨_,_,c,_,z,_,eq⟩ := rr.element T
  unfold R5TranslateVerified.Rel at img
  rw [l.2.1 trivial] at img
  exact (memAt_iff L.H.innerCore row (T.bel 4 (.inr rfl) img) mw lw
    (slots.read rr.length (by decide) m (by simp) c)
    (slots.read rr.length (by decide) b (fun _ => hy) z)).2.trans eq.symm

variable (routes : Routes J r) (ok : R5TranslateSymbols.Compatible R J u o)
    {W : Diagram R (ruleFor J R (entries L r) u o)}
include tr row routes ok in
theorem program (hi : i ≠ R.zero) : Reads J W s d t (Rel R i x y) := by
  intro e n σ τ v f w g rr sv img mw lw pw slots
  obtain ⟨_,_,_,_,k⟩ := rr.call.step
  have l := k.2.1 (R.left_pair _ _)
  simp only [R5TranslateVerified.Rel,R.right_pair,R.left_pair] at l
  obtain ⟨m,b⟩ := inside l.1.2
  obtain ⟨⟨X,c,nx⟩,⟨Z,z,nz⟩,eq⟩ := rr.relation hi
  unfold R5TranslateVerified.Rel at img
  rw [l.2.2 hi] at img
  have lft := R5TranslateNumber.read_rel img
  rcases split_index R i with h|⟨i',h⟩
  · exact (hi h).elim
  rw [h] at lft eq
  exact program_read (x:=⟨X,nx⟩) (y:=⟨Z,nz⟩) (i:=i') tr row routes ok mw lw rr.row rr.length pw sv
    lft eq (slots.read rr.length (by decide) m (by simp) c)
      (slots.read rr.length (by decide) b (by simp) z) c z

/-- `Cursor` 取自原树，下降时原码的参数和移动后的参数同步变化。 -/
def At (J : F.Context G) (Q : Diagram R A) (s : Bool) (b : N L) (d t : Obj V) (p : N L) :=
  ∀ i, Cursor R s b i p → Reads J Q s d t (moved R s i p)

variable (dec : Decoder R W.d Y W.I) (tags : Tags J W)
include tr row routes ok dec tags in
theorem step (ih : ∀ q, R5UpperTranslation.Child R p q → At J W s b d t q) : At J W s b d t p := by
  intro i c
  have ch := R5TranslateRows.children c.syn
  rcases c.view with ⟨_,_,_,h⟩|⟨_,_,z,l,h⟩|⟨_,ne,_,_,h⟩|⟨_,_,h⟩|⟨k,h,u⟩|⟨k,h,u,v⟩|⟨k,h,u⟩|⟨k,h,u⟩
  · rw [h]; exact equal row
  · rw [h]
    apply element tags row
    rintro rfl
    by_cases m : R.right (R.right (R.right p)) = R.zero
    · exact .inl (z m)
    right
    rw [l m,if_pos rfl]
    have a : R.zero < R.right (R.right (R.right p)) :=
      lt_of_le_of_ne (by rw [R.z]; exact R.M.zero _) (Ne.symm m)
    have inc {x y : N L} (h : x<y) : R.S x<R.S y := by rw [R.s,R.M.lt_next_iff,R.M.next]; exact h
    exact inc (inc (inc a))
  · rw [h]; exact program tr row routes ok ne
  · rw [h]; exact member tags row
  · rw [h]; exact negative dec row (ih _ (ch.1 k) _ u)
  · rw [h]; exact conjunction dec row (ih _ (ch.2.1 k).1 _ u) (ih _ (ch.2.1 k).2 _ v)
  · exact quantifier dec tags tr row (by decide) h (ih _ (ch.2.2 (.inl k)) _ u)
  exact quantifier dec tags tr row (by decide) h (ih _ (ch.2.2 (.inr k)) _ u)
end
end R5TranslateRepresent
