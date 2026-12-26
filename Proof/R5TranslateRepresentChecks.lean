import R5TranslateRepresentState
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
open BoundedDef
open R5TranslatePool (Codes small)
variable {B C H K : Obj V} (I : Index R s)

/-- 程序图的结果只查两个数值。量化前缀的值时用两表实际的载体作界。 -/
def CheckPrefix (J : F.Context G) (a w : Obj V) :=
  Graph.Entry (inL V) w (J.σ 0) L.H.natural ∧ Graph.Entry (inL V) w (J.σ 1) F.B.D.val ∧
  ∀ k, Mem (inL V) k J.n → ∀ X, Mem (inL V) X a → ∀ Y, Mem (inL V) Y F.c →
    Graph.Entry (inL V) w k X → Graph.Entry (inL V) J.v k Y →
    ∀ x, Mem (inL V) x L.H.natural → ∀ y, Mem (inL V) y L.H.natural →
      (Graph.Entry (inL V) X x y ↔ Graph.Entry (inL V) Y x y)

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem prefix_iff (row : RowTest (inL V) a d t) (mw : Mem (inL V) w d) :
    CheckPrefix J a w ↔ Prefix J w := by
  obtain ⟨_,_,_,rw⟩ := (row.1.1 _).mp mw
  obtain ⟨_,_,_,rv⟩ := (F.row.1.1 _).mp J.mv
  constructor
  · rintro ⟨h,k,r⟩
    refine ⟨?_,fun j m X Y u l x y => r j m X (rw _ _ u) Y (rv _ _ l) u l _ x.property _ y.property⟩
    intro j hj
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact h
    exact k
  exact fun h => ⟨h.1 0 (by decide),h.1 1 (by decide),
    fun k m X _ Y _ l u x mx y my => h.2 k m X Y l u ⟨x,mx⟩ ⟨y,my⟩⟩

def CheckSort (F : Frame L) (j : ℕ) (z C B w v : Obj V) :=
  let N := L.H.natural
  ∀ i, Mem (inL V) i N → Graph.Entry (inL V) (I.uses j false) z i →
    ∀ l, Mem (inL V) l N → Graph.Entry (inL V) B i l →
      ∃ y, Mem (inL V) y (domain F j) ∧ Graph.Entry (inL V) v l y ∧
        (Graph.Entry (inL V) (I.uses j true) z i →
          ∀ k, Mem (inL V) k N → Graph.Entry (inL V) C i k → Graph.Entry (inL V) w k y)

def CheckSlots (F : Frame L) (z C B w v : Obj V) := CheckSort I F 0 z C B w v ∧
  CheckSort I F 1 z C B w v ∧ CheckSort I F 2 z C B w v

theorem checks_iff {z : N L} : CheckSlots I F z.val C B w v ↔
    ∀ j, j ≤ 2 → CheckSort I F j z.val C B w v := by
  constructor
  · rintro ⟨h,k,l⟩ j hj
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> assumption
  exact fun u => ⟨u 0 (by decide),u 1 (by decide),u 2 le_rfl⟩

theorem extract {z h : N L} (live : Live R s z h) (fin : FiniteOrd (inL V) n.val)
    (cw : Codes L n.val C (τ false)) (cv : Codes L n.val B (σ false))
    (check : CheckSlots I F z.val C B w v) :
    Cursor R s (R.left h) (R.left (R.right z)) (R.left z) ∧ Call R (stack R z) (part R s z) ∧
    SoundSlots R F σ v (dep R (part R s z)) (width R (part R s z)) (stack R z) ∧
    Slots R s (stack R z) (part R s z) τ σ w v := by
  obtain ⟨a,b,c,d,o,p,r,f,l,m,u⟩ := live
  have get (j : ℕ) (hj : j ≤ 2) (i : N L) (hi : i < width R (part R s z)) :=
    let x := dest R j (stack R z) i
    (checks_iff I).mp check j hj x.val x.property
      ((I.uses_iff j false z x).mpr ⟨i,hi,rfl,by simp⟩) _
      (small L fin (cv.slot x)) (cv.get fin x)
  refine ⟨⟨a,b,c,d⟩,⟨o,_,_,p,r,f⟩,?_,?_⟩
  · intro j hj i hi
    obtain ⟨y,ty,t,_⟩ := get j hj i hi
    refine ⟨?_,y,t,ty⟩
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl
    · exact l i hi
    · exact m i hi
    exact u i hi
  intro j hj i hi ok
  obtain ⟨y,_,hv,t⟩ := get j hj i hi
  let x := dest R j (stack R z) i
  exact ⟨y,t ((I.uses_iff j true z x).mpr ⟨i,hi,rfl,fun _ => ok⟩) _
    (small L fin (cw.slot x)) (cw.get fin x),hv⟩

theorem pack {z : N L} (lv : Graph.OnDomain (inL V) v n.val)
    (cw : Codes L n.val C (τ false)) (cv : Codes L n.val B (σ false))
    (ty : SoundSlots R F σ v (dep R (part R s z)) (width R (part R s z)) (stack R z))
    (slots : Slots R s (stack R z) (part R s z) τ σ w v) : CheckSlots I F z.val C B w v := by
  apply (checks_iff I).mpr
  intro j hj i mi used l ml m
  let x : N L := ⟨i,mi⟩
  obtain rfl := (cv.entry x l ml).mp m
  obtain ⟨k,hk,ek,_⟩ := (I.uses_iff j false z x).mp used
  obtain ⟨y,hy,ty'⟩ := (ty j hj k hk).2
  rw [ek] at hy
  refine ⟨y,ty',hy,?_⟩
  intro req o mo a
  obtain rfl := (cw.entry x o mo).mp a
  obtain ⟨k',hk',ek',b⟩ := (I.uses_iff j true z x).mp req
  obtain ⟨_,c,t⟩ := slots j hj k' hk' (b rfl)
  rw [ek'] at c t
  exact lv.single t hy ▸ c

theorem activate (cur : Cursor R s b i p) (call : Call R e (moved R s i p))
    (ty : SoundSlots R F σ v (dep R (moved R s i p)) (width R (moved R s i p)) e) :
    ∃ h, R.left h = b ∧ Live R s (R.pair p (R.pair i e)) h := by
  obtain ⟨n,l,a,t,y⟩ := call.closed
  refine ⟨R.pair b (R.pair n l),R.left_pair _ _,?_⟩
  simp only [Live,stack,part,R.left_pair,R.right_pair]
  exact ⟨cur.ok,cur.syn,cur.inside,cur.room,call.syn,a,t,y,
    fun j m => (ty 0 (by decide) j m).1,fun j m => (ty 1 (by decide) j m).1,
    fun j m => (ty 2 le_rfl j m).1⟩
end
end R5TranslateRepresent
