import R5ClockQuerySwap
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ClockQuery
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified R5TranslateLow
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
    {p q x y d w n b e i : N L} {f g v u : Obj V} {σ τ : Env L}
open R5TranslateRepresent (Prefix Transfer)
variable {P z W I H X t a c : Obj V}

structure Tail (R : RawModel (E L)) (n : N L) (v z W I H X : Obj V) : Prop where
  sub : Sub (inL V) v z
  len : Graph.OnDomain (inL V) z (ar R n).val
  table : Graph.Entry (inL V) z n.val W
  stage : Graph.Entry (inL V) z (R.S n).val I
  hist : Graph.Entry (inL V) z (R.S (R.S n)).val H
  test : Graph.Entry (inL V) z (R.S (R.S (R.S n))).val X

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem small {j : ℕ} (m : Mem (inL V) u (domain F j)) : Mem (inL V) u L.c := by
  match j with
  | 0 => exact L.trans _ L.numObj.property _ m
  | 1 => exact L.trans _ F.B.D.property _ m
  | _+2 => exact ((F.families _).mp m).1

theorem read_slots (s : Slots R σ e p (Start R F v n)) (h : Tail R n v z W I H X) :
    Mem (inL V) W F.fam ∧ Mem (inL V) I F.B.D.val ∧ Mem (inL V) H F.fam ∧ Mem (inL V) X F.B.D.val →
    SoundSlots R F σ z (dep R p) (width R p) e := by
  rintro ⟨w,i,k,x⟩ j hj l hl
  obtain ⟨m,r⟩ := s j hj l hl
  refine ⟨m,?_⟩
  rcases r with ⟨u,t,b⟩|⟨rfl,_,r⟩|⟨rfl,_,r⟩|⟨rfl,_,r⟩|⟨rfl,_,r⟩
  · exact ⟨u,h.sub.move t,b⟩
  all_goals unfold Typed; rw [r]
  · exact ⟨W,h.table,w⟩
  · exact ⟨I,h.stage,i⟩
  · exact ⟨H,h.hist,k⟩
  exact ⟨X,h.test,x⟩

theorem match_slots (s : Slots R σ e p (Start R F v n)) (l : Graph.OnDomain (inL V) v n.val)
    (k : Params J v n.val P) (h : Tail R n v z W I H X) (g : Tail R n P u a H I X) :
    R5TranslateRepresent.Slots R true e p (flipped R n σ) σ u z := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  have up (t : N L) : t < R.S t := by rw [R.s]; exact R.M.lt_next _
  have ne {a b : N L} (t : a < b) : a.val ≠ b.val := fun e => t.ne (Subtype.ext e)
  intro j hj i hi read
  simp only [flipped,Bool.false_eq_true,↓reduceIte]
  rcases (s j hj i hi).2 with ⟨x,r,b⟩|⟨rfl,rfl,_⟩|⟨_,_,r⟩|⟨_,_,r⟩|⟨_,_,r⟩
  · let y := σ false (dest R j e i)
    let d : N L := ⟨y,L.H.innerCore.ord.1 _ n.property _ (l.domain r)⟩
    have m := ((order L R d n).mpr (l.domain r)).trans (up _)
    rw [flipAt,if_neg (ne m),if_neg (ne (m.trans (up _)))]
    exact ⟨_,g.sub.move (k.keep r (small b)),h.sub.move r⟩
  · rcases read rfl rfl with eq|lt
    · exact ((up R.zero).ne eq.symm).elim
    exact (lt.not_ge (show R.S R.zero ≤ num R 3 from ((up (R.S R.zero)).trans (up _)).le)).elim
  · rw [r,flipAt,if_pos rfl]; exact ⟨_,g.hist,h.stage⟩
  · rw [r,flipAt,if_neg (ne (up (R.S n))).symm,if_pos rfl]; exact ⟨_,g.stage,h.hist⟩
  rw [r,flipAt,if_neg (ne ((up (R.S n)).trans (up _))).symm,if_neg (ne (up (R.S (R.S n)))).symm]
  exact ⟨_,g.test,h.test⟩

theorem prefix_data (k : Params J v n.val P) (h : Tail R n P z W I H X) (sub : Sub (inL V) J.v v)
    (l : Graph.OnDomain (inL V) v n.val) :
    Prefix J z := by
  refine ⟨fun j a => h.sub.move (k.pre.1 j a),?_⟩
  intro i mi A B ea eb
  obtain ⟨b,w,_⟩ := k.length.2 _ (l.domain (sub.move eb))
  rw [h.len.single ea (h.sub.move w)]
  exact k.pre.2 _ mi _ _ w eb
end
end R5ClockQuery
