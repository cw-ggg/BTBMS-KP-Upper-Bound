import R5TranslateLowReading
import R5TranslateLowClock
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
variable {s : Bool} {b i e : N L}

/-- 原内部树与改名结果同步下降。原第二种绑定无论变量名如何都只成为实数量词。 -/
def View (R : RawModel (E L)) (s : Bool) (b i p : N L) :=
  let t := R.left p
  let u := R.right p
  let x := R.left u
  let q := R.right u
  let y := R.left q
  let z := R.right q
  let m := moved R s i
  let v := numberAt R s i
  let W := familyAt R s z
  (t=num R 0 ∧ Moves R s i x ∧ Moves R s i q ∧ m p=Eqn R (v x) (v q)) ∨
  (t=num R 1 ∧ x=R.zero ∧ (z=R.zero → W=R.zero) ∧
    (z≠R.zero → W=if s then R.S (R.S (R.S z)) else z) ∧ m p=Rel R R.zero y W) ∨
  (t=num R 1 ∧ x≠R.zero ∧ Moves R s i y ∧ Moves R s i z ∧ m p=Rel R x (v y) (v z)) ∨
  (t=num R 2 ∧ Moves R s i x ∧ m p=R.pair (num R 2) (R.pair (v x) q)) ∨
  (t=num R 3 ∧ m p=neg R (m u) ∧ Cursor R s b i u) ∨
  (t=num R 4 ∧ m p=Con R (m x) (m q) ∧ Cursor R s b i x ∧ Cursor R s b i q) ∨
  (t=num R 5 ∧ Binder R 0 (m p) (moved R s (R.S i) q) ∧ Cursor R s b (R.S i) q) ∨
  (t=num R 6 ∧ Binder R 1 (m p) (m q) ∧ Cursor R s b i q)

theorem Cursor.view (c : Cursor R s b i p) : View R s b i p := by
  obtain ⟨a,l,k,h,y,t,r⟩ := c.step
  rcases c.syn.root R with ⟨e,_⟩|⟨e,_⟩|⟨e,_⟩|⟨e,d,_⟩|⟨e,d,g,_⟩|⟨e,d,_⟩|⟨e,d,_⟩
  · exact .inl ⟨e,a e⟩
  · by_cases m : R.left (R.right p) = R.zero
    · exact .inr (.inl ⟨e,m,(l e).1 m⟩)
    exact .inr (.inr (.inl ⟨e,m,(l e).2 m⟩))
  · exact .inr (.inr (.inr (.inl ⟨e,k e⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨e,h e,(c.down d).1⟩))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨e,y e,(c.down d).1,(c.down g).1⟩)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨e,.inl ⟨rfl,_,t e⟩,(c.down d).2⟩))))))
  exact .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨e,.inr (.inl ⟨rfl,r e⟩),(c.down d).1⟩))))))

/-- 进入实际概括矩阵。适用于任意类型正确的候选集合和测试对象。 -/
theorem ca_matrix {k : GapStudy.ThreeSort.Kind} (h : CA R k b p) :
    let j := GapStudy.ThreeSort.Tagged.KindIndex k
    let q := moved R false R.zero b
    let d := R.S (dep R q)
    let a := bind R j (init R d) (R.S d)
    let τ := push (push σ false R.zero n.val) false (R.S d) (R.S n).val
    View R false b R.zero b ∧
    ∀g, Q.I (code R a q) (R.S (R.S n)).val τ g → TypedAt R F σ v n.val d (width R q) →
    ∀u W X z, Mem (inL V) u F.d → Val.Append (inL V) v W u → Mem (inL V) X (domain F j) →
    Mem (inL V) z F.d → Val.Append (inL V) u X z → Reading F Q a q (R.S (R.S n)) τ z g := by
  refine ⟨h.1.root.view,?_⟩
  intro g r t u W X z mu au mx mz az
  have lu := kp_push_length L.H.innerCore F.row mu t.1 (succ R _) au
  exact ⟨h.2.2.2.1.root,r,ca_slots h t mu au mx az,mz,kp_push_length L.H.innerCore F.row mz lu (succ R _) az⟩

theorem clock_start (h : Clock R b p) :
    let a := moved R true R.zero b
    View R true b R.zero b ∧ Spine R a ∧
    (Q.I (code R (e₀ R a) (ax R a)) n.val σ f → Mem (inL V) v F.d →
      TypedAt R F σ v n.val (dep R (ax R a)) (width R (ax R a)) →
      Reading F Q (e₀ R a) (ax R a) n σ v f) := by
  obtain ⟨o,c,k,_⟩ := h
  rw [ax_eq] at c k
  exact ⟨o.root.view,spine _ c k,fun i m t => ⟨k.root,i,initial_slots c.1 t,m,t.1⟩⟩
end
end R5TranslateLow
