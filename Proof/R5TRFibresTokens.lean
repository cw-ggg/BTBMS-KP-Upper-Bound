import R5TRFibresRows
import R5TRPropagateLate
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRFibres
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)

def axis := sum G (point G) W.signs

theorem axisPaid : Paid (axis W) := sumPaid G _ _ (pointPaid G) W.well

theorem stamped (α : M.R) : (axis W).has (stamp G α) := .inr ⟨_,rfl,rfl⟩

def Past (p b : M.R) := (axis W).has b ∧ G.edge F b p

theorem pastLow {X : Type} {Γ : Ctx M X} {p b : X → M.R} (x : Real Γ p) (z : Real Γ b) :
    Simple Γ (fun u => Past W F (p u) (b u)) :=
  (z.unary (axisPaid W).low.has).and (z.edge G x (Term.const _))

def Late (q tok : M.R) := ∀ i, ∃ b, Past W F (Rows.mother G (G.col q i)) b ∧
    (axis W).lt b (stamp G (G.pair q tok))

theorem lateLow {X : Type} {Γ : Ctx M X} {q tok : X → M.R} (x : Real Γ q) (z : Real Γ tok) :
    Simple Γ (fun u => Late W F (q u) (tok u)) := by
  refine allN ?_
  intro _ _ _ r _ j
  refine exR ?_
  intro _ _ _ k _ b
  have m := r.trans k
  exact (pastLow W F (Register.momLow (x.comp m) (num (k.num j))) (real b)).and
    ((real b).binary ((Real.const _).pair G ((x.pair G z).comp m)) (axisPaid W).low.lt)

/-- The old write chosen at each coordinate is an internal function of its
mother. The repeat token is above every one of those writes at once. -/
theorem late (q : M.R) (sel : ∀ i, Written G (axis W) F (Rows.mother G (G.col q i))) :
    ∃ tok, Late W F q tok := by
  let p := Register.mom G q
  let P (i : M.N) (b : M.R) := Past W F (p i) b ∧
    ∀ u, Past W F (p i) u → ¬ (axis W).lt u b
  have single (i) : ∃! b, P i b := by
    obtain ⟨H,h⟩ := unary_family G.low (P:=fun b => G.edge F b (p i))
      (fun b => G.edge_def (Term.const _) b (Term.const _))
    obtain ⟨b,hb,e⟩ := sel i
    obtain ⟨y,d,k,r⟩ := (axisPaid W).wf H ⟨b,hb,(h _).mpr e⟩
    refine ⟨y,⟨⟨d,(h _).mp k⟩,fun u t v => r u t.1 v ((h _).mpr t.2)⟩,?_⟩
    intro u t
    rcases (axisPaid W).order.tri u y t.1.1 d with l|l|l
    · exact (r u t.1.1 l ((h _).mpr t.1.2)).elim
    · exact l
    exact (t.2 y ⟨d,(h _).mp k⟩ l).elim
  let tag i := (single i).choose
  have low : Numeric M tag := by
    intro X Γ i a
    constructor
    intro Y Δ π r y b
    have v := Register.momLow (G:=G) (Real.const q) (a.comp r)
    have l : Simple Δ (fun u => P (i (π u)) (y u)) := by
      refine (pastLow W F v (real b)).and (allR ?_)
      intro _ _ _ k _ t
      exact (pastLow W F (v.comp k) (real t)).imp ((axisPaid W).low.lt t (k.real b)).neg
    exact l.congr fun _ => ⟨fun h => (single _).unique (single _).choose_spec.1 h,
      fun e => e ▸ (single _).choose_spec.1⟩
  obtain ⟨tok,u⟩ := W.repeatAbove (x:=fun i => G.col (tag i) G.one)
    (fun i => G.col_def (low i) (Local.Num.const _)) q
  refine ⟨tok,fun i => ⟨tag i,(single i).choose_spec.1.1,?_⟩⟩
  have hb : (axis W).has (tag i) := (single i).choose_spec.1.1.1
  have ht : (tagged G W.signs (G.numeral G.one)).has (stamp G (G.pair q tok)) := ⟨_,rfl,rfl⟩
  rcases hb with r|r
  · exact .inl ⟨r,.inl ht⟩
  refine .inr ⟨r,ht,?_⟩
  obtain ⟨x,_,e⟩ := r
  have col : G.col (tag i) G.one = x := by
    rw [←e]; exact M.real_ext fun j => (G.col_mem _ _ _).trans (G.right _ _ _)
  exact ⟨x,_,by rw [←col]; exact u i,e,rfl⟩

def Token (q tok : M.R) := Late W F q tok ∧ ∀ t, Late W F q t → ¬W.signs.lt t tok

theorem tokenLow : Binary (M:=M) (Token W F) := by
  intro _ _ _ _ q b
  exact (lateLow W F (real q) (real b)).and (allR fun _ k _ t =>
    (lateLow W F (real (k.real q)) (real t)).imp (W.well.low.lt t (k.real b)).neg)

def tokens := (binary_family G (tokenLow W F)).choose

theorem tokenAt (q tok : M.R) : G.edge (tokens W F) q tok ↔ Token W F q tok :=
  (binary_family G (tokenLow W F)).choose_spec q tok

theorem uniqueToken {q b d : M.R} (s : G.edge (tokens W F) q b) (t : G.edge (tokens W F) q d) :
    b = d := by
  obtain ⟨v,r⟩ := (tokenAt W F q b).mp s
  obtain ⟨u,k⟩ := (tokenAt W F q d).mp t
  rcases W.well.order.tri b d rfl rfl with l|l|l
  · exact (k b v l).elim
  · exact l
  exact (r d u l).elim

variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} {D : Frozen G} {n : ℕ}

theorem grant {q : M.R} (r : ∀ i, (T f D (axisPaid W) F n).Offer (G.col q i)) :
    ∃! tok, G.edge (tokens W F) q tok := by
  obtain ⟨b,u⟩ := late W F q (by
    intro i
    obtain ⟨p,j,x,h,e⟩ := r i
    rw [e,(Rows.fields _ _ _).2]
    exact (written_iff G (axisPaid W) F p).mp h.1)
  obtain ⟨H,v⟩ := unary_family G.low (P:=Late W F q)
    (fun t => lateLow W F (Real.const _) (real t))
  obtain ⟨d,_,w,s⟩ := W.well.wf H ⟨b,rfl,(v b).mpr u⟩
  have e := (tokenAt W F q d).mpr ⟨(v _).mp w,fun t k l => s t rfl l ((v _).mpr k)⟩
  exact ⟨d,e,fun _ h => uniqueToken W F h e⟩

end
end R5TRFibres
