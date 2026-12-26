import R5TRNeighborsReturn
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRNeighbors
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

variable {f} {A tag : M.R} {L U : M.N}
open OmegaY.PTO.Gap.SetTree (Term)
section
variable (G) (B : Axis M) (E : M.R → M.R → Prop)

/-- A record can have several price witnesses. Comparing every pair
makes the proof independent of any external choice of a sequence. -/
def pull : Axis M where
  has t := ∃ x, E t x ∧ GoodAt G B x
  lt t u := ∀ x y, E t x → E u y → GoodAt G B x → GoodAt G B y → B.lt x y

omit [LinearOrder M.N] [Zero M.N] in
theorem lowGood (d : B.Defined) : Unary (M:=M) (GoodAt G B) := by
  intro _ _ _ x
  exact (d.has x).and (Simple.neg (exR fun _ r _ u => (streamLow G B d u).and
    ((G.col_def (real u) (Local.Num.const G.zero)).eq (real (r.real x)))))

omit [LinearOrder M.N] [Zero M.N] in
theorem pullLow (d : B.Defined) (e : Binary (M:=M) E) : (pull G B E).Defined := by
  constructor
  · intro _ _ _ t
    exact exR fun _ r _ x => (e (r.real t) x).and (lowGood G B d x)
  intro _ _ _ _ t u
  refine allR ?_
  intro _ _ _ r _ x
  refine allR ?_
  intro _ _ _ s _ y
  have h := r.trans s
  exact (e (h.real t) (s.real x)).imp ((e (h.real u) y).imp ((lowGood G B d (s.real x)).imp
    ((lowGood G B d y).imp (d.lt (s.real x) y))))

omit [LinearOrder M.N] [Zero M.N] in
theorem pullGood (w : HasW G) (d : B.Defined) (e : Binary (M:=M) E) (t : M.R)
    (h : (pull G B E).has t) : GoodAt G (pull G B E) t := by
  refine ⟨h,?_⟩
  rintro ⟨u,v,rfl⟩
  obtain ⟨F,m⟩ := unary_family G.low (P:=fun x => GoodAt G B x ∧ ∃ i, E (G.col u i) x)
    (fun x => (lowGood G B d x).and (exN fun _ r _ i =>
      ((G.col_def (Real.const u) (num i)).binary (real (r.real x)) e)))
  obtain ⟨A,I,k,o⟩ := w
  have sel : Selection M (fun z => M.upper z I) (G.edge A) :=
    ⟨o.2.2.2,fun {_ _} => o.2.2.1 _ _,fun a b => G.edge_def (Term.const _) a b⟩
  obtain ⟨x,r,g⟩ := h
  have a := (m x).mpr ⟨g,G.zero,r⟩
  obtain ⟨z,y⟩ := stream_of_failure G sel (P:=fun b => M.upper b F)
    (fun i => Simple.elem i (Term.const _)) d.lt (fun b _ => k b) (F:=F) ⟨x,a,a⟩ (by
      rintro ⟨c,b,_,l⟩
      obtain ⟨j,i,s⟩ := (m c).mp b
      obtain ⟨p,hp,t⟩ := v.1 (G.succ i)
      have q := (m p).mpr ⟨t,_,hp⟩
      exact l _ q (v.2 i p c hp s t j) q)
  exact ((m _).mp (y.1 G.zero)).1.2 ⟨z,⟨fun i => ((m _).mp (y.1 i)).1.1,y.2⟩,rfl⟩

omit [LinearOrder M.N] [Zero M.N] in
theorem earlier (w : HasW G) (d : B.Defined) (e : Binary (M:=M) E)
    {L : R5TRReadback.Letters G} {b : M.R}
    (cover : ∀ t, L.Used b t → ∃ x, E t x ∧ GoodAt G B x)
    (cmp : ∀ a c t u x y, L.Rep a b t → L.Rep c b u → L.alphabet.lt a c →
      E t x → E u y → B.has x → B.has y → B.lt x y) : L.Earlier b :=
  ⟨_,pullLow G B E d e,fun a c t u ha hc l x y v r g h => cmp a c t u x y ha hc l v r g.1 h.1,
    fun t h => pullGood G B E w d e t (cover _ h)⟩
end
end
end R5TRNeighbors
