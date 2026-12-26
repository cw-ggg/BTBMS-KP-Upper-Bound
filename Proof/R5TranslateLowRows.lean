import R5TranslateLowClock
import R5TranslateLowCA
import R5TranslateProgramFinish
set_option autoImplicit false
set_option maxHeartbeats 1800000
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
open R5TranslateRec (matrixCode)
open R5TranslateRows (Axioms ValidAt budget rank)
open R5UpperChecker (pr_sorts pr_number pr_logic)

/-- 叶类保存原数码、实际环境和低型证书，未把该行的表值放进识别式。 -/
def Lines (J : F.Context G) (Q : Diagram R A) (m f : Obj V) :=
  ∃ n : N L, ∃ b p σ, n.val=m ∧ I J Q p n.val σ f ∧
  ((∃ k, CA R k b p ∧ CaData J Q k b n σ) ∨
    Clock R b p ∧ (Spine R (moved R true R.zero b) → ClockData J Q (moved R true R.zero b) n σ))

theorem valid (D : Decoder R Q.d Y Q.I) (T : Tags J Q) : ValidAt J (Lines J Q) := by
  rintro _ _ ⟨n,b,p,σ,rfl,i,⟨k,z,w⟩|⟨z,w⟩⟩ _
  · exact ca_true D T z i w
  exact clock_true D T z i w

/-- 在未交给其他叶类的行上，只需核对实际预算内副本。 -/
def Residue (R : RawModel (E L)) (u : N L) :=
  Run R (leafTest pr_number) u ∨ Fixed R (R.left u) ∨ Run R (leafTest pr_logic) u

def Other (J : F.Context G) (Q : Diagram R A) (h C : N L) (a : Obj V → Obj V → Prop) :=
  ∀ i, i < R.S (top R h) → Residue R (slot R h i) → ∀ (n : N L) σ f,
    budget R C (rank R i 2) n → I J Q (stmt R h i) n.val σ f →
      PropAx (inL V) n.val f ∨ J.Leaf n.val f ∨ a n.val f

def Matrices (J : F.Context G) (Q : Diagram R A) (h C : N L) :=
  ∀ i, i < R.S (top R h) → ¬Residue R (slot R h i) → ∀ (n : N L) σ f,
    budget R C (rank R i 2) n → I J Q (stmt R h i) n.val σ f →
      let b := matrixCode R (slot R h i)
      (∀ k, CA R k b (stmt R h i) → CaData J Q k b n σ) ∧
      (Clock R b (stmt R h i) → Spine R (moved R true R.zero b) → ClockData J Q (moved R true R.zero b) n σ)

variable {h C : N L} {a : Obj V → Obj V → Prop}

theorem assemble (ok : Accepted L B h) (D : Decoder R Q.d Y Q.I) (T : Tags J Q)
    (m : Matrices J Q h C) (o : Other J Q h C a) (v : ValidAt J a) :
    Axioms R h C (I J Q) (fun n f => J.Leaf n f ∨ Lines J Q n f ∨ a n f) ∧
    ValidAt J (fun n f => Lines J Q n f ∨ a n f) := by
  constructor
  · intro i b l n σ f budget u
    by_cases s : Residue R (slot R h i)
    · exact (o i b s n σ f budget u).imp_right fun y => y.imp_right Or.inr
    have t := m i b s n σ f budget u
    rcases l with num|so|logic
    · exact (s (.inl num)).elim
    · refine .inr (.inr (.inl ⟨n,matrixCode R (slot R h i),stmt R h i,σ,rfl,u,?_⟩))
      rcases ((line R ok b).2).mp so with fixed|ca|ca|clock
      · exact (s (.inr (.inl fixed))).elim
      · exact .inl ⟨_,ca,t.1 _ ca⟩
      · exact .inl ⟨_,ca,t.1 _ ca⟩
      exact .inr ⟨clock,t.2 clock⟩
    exact (s (.inr (.inr logic))).elim
  rintro n f (e|e) wf
  · exact valid D T n f e wf
  exact v n f e wf

open R5TranslateProgram (DiagramFor Terminal LeavesAt)
variable {W : DiagramFor J R A h d} {b : Bool} {S t : Obj V}

theorem reduce (ok : Accepted L B h) (z : Terminal J R A h b d W Y S f t)
    (m : Matrices J W h (R5TranslateRows.cap R h (R5TranslateRows.width J R))) :
    LeavesAt J W h ↔ ∃ a, Other J W h (R5TranslateRows.cap R h (R5TranslateRows.width J R)) a ∧
      ValidAt J a := by
  constructor
  · rintro ⟨a,o,u⟩
    refine ⟨a,?_,u⟩
    intro i hi r
    apply o i hi
    rcases r with k|k|k
    · exact .inl k
    · exact .inr (.inl (((line R ok hi).2).mpr (.inl k)))
    exact .inr (.inr k)
  rintro ⟨_,o,u⟩
  exact ⟨_,assemble ok z.original.decoder (tags z.original.agreed A W) m o u⟩

theorem copies (z : Terminal J R A h b d W Y S f t) {i : N L} (hi : i<R.S (top R h))
    (l : Sub (inL V) J.n n.val) {X Z : Obj V} (u : Maps L n.val X Z σ) :
    ∃! g, I J W (stmt R h i) n.val σ g ∧ Well (inL V) g n.val ∧
      R5TranslateRows.Read R W.d S (stmt R h i) n g := by
  have syn := ((R5TranslateSymbols.strict R z.accepted).1.step R hi).1
  obtain ⟨g,w,r⟩ := z.original.general l u syn
  exact ⟨g,⟨⟨l,w⟩,z.original.decoder.well w,(z.decode.read _ _ _).mpr ⟨σ,l,w⟩⟩,
    fun _ p => r _ p.1.2⟩
end
end R5TranslateLow
