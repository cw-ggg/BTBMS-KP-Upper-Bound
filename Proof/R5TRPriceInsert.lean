import R5TRPricePromote
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRPrice
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open scoped R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {X : Type} {Γ : Ctx M X}
  {W : Window G} {F H C : M.F} {P : Axis M} {x y z q tok t : M.R}
variable {v b u : M.R} {L : M.F} {w : HasW G}
variable {k i : M.N} (facts : Facts M)
open OneY.PairPTO OneY.PairPTO.Calibration Encodable Denumerable
open GapStudy.ThreeSort.Arithmetic OmegaY.PTO.Sentence
open R5TRLastWord (named)
variable {s a r n j : M.N} {e g h : M.R} {D : Frozen G}
variable {d l : M.N} (f : Frame path R)

include f in
theorem shiftLow (d : M.N) : Binary (M:=M) (shift G R d) := by
  intro _ _ _ _ x y
  refine R5TRSplit.extendLow G (p:=fun _ => R5TRSplit.extend G
    (R5TRSplit.extend G (offset G R d))) (real x) (real y) ?_
  intro _ _ _ _ _ _ a b
  refine R5TRSplit.extendLow G (p:=fun _ => R5TRSplit.extend G (offset G R d)) a b ?_
  intro _ _ _ _ _ _ u v
  refine R5TRSplit.extendLow G (p:=fun _ => offset G R d) u v ?_
  intro _ _ _ _ _ _ r t
  refine exN ?_
  intro _ _ _ g _ i
  exact (((num i).numeral G).eq (r.comp g)).and
    (((addLow f (Local.Num.const d) (num i)).numeral G).eq (t.comp g))

include facts in
theorem subtract (R : RawModel M.pred) (l i : M.N) :
    l ≤ add R l i ∧ sub R (add R l i) l = i := by
  have t := transfer facts R (P:=fun B z => ¬ add B (B.left z) (B.right z) < B.left z ∧
      sub B (add B (B.left z) (B.right z)) (B.left z) = B.right z)
    (by track_pr) (by intro z; unfold add R5TRTrack.sub; action_std; omega) (R.pair l i)
  simp only [R.left_pair,R.right_pair] at t
  exact ⟨le_of_not_gt t.1,t.2⟩

include f facts in
/-- Inserting a translated tape after an arbitrary internal prefix is
itself coded by a real of the model. -/
theorem insertExists (hu : Legal D u) (hv : Legal D v) (d l : M.N) :
    ∃ z, Legal D z ∧ (∀ i, i < l → G.col z i = G.col v i) ∧
      ∀ i, shift G R d (G.col u (R.S i)) (G.col z (add R l i)) := by
  let a := shiftStrict (R:=R) facts D d
  let b i := (a.one _ (hu (R.S (sub R i l)))).choose
  have e (i) : shift G R d (G.col u (R.S (sub R i l))) (b i) :=
    (a.one _ (hu _)).choose_spec.1
  have low {Y : Type} {Δ : Ctx M Y} {t : Y → M.N} (p : Local.Num Δ t) :
      Real Δ (fun i => b (t i)) := by
    have r : Local.Num Δ (fun i => R.S (sub R (t i) l)) := by
      unfold R5TRTrack.sub
      rw [←f.p.pack,←f.p.succ]
      exact (appLow (R:=R) (program_pr pr_sub) (p.pair G (Local.Num.const l))).next G
    constructor
    intro _ _ _ k y hy
    refine ((G.col_def (Real.const u) (r.comp k)).binary (real hy) (shiftLow (G:=G) (f:=f) d)).congr ?_
    intro i
    exact ⟨fun z => (a.one _ (hu _)).unique (e _) z,fun p' => p' ▸ e _⟩
  let z i := if i < l then G.col v i else b i
  have data {Y : Type} {Δ : Ctx M Y} {t : Y → M.N} (p : Local.Num Δ t) :
      Real Δ (fun i => z (t i)) := by
    have h : Simple Δ (fun i => t i < l) := by
      have q := p.lt (Local.Num.const l); rw [R.less] at q; exact q
    exact R5TRReadback.branch h (G.col_def (Real.const _) p) (low p)
  obtain ⟨w,r⟩ := G.of_bits (P:=fun i j => M.lower j (z i)) (fun i j => (num j).mem (data (num i)))
  have got (i) : G.col w i = z i := M.real_ext (r _)
  refine ⟨w,fun i => ?_,fun i h => by simp only [got,z,if_pos h],?_⟩
  · rw [got]; unfold z
    split
    · exact hv _
    exact a.mem _ _ (hu _) (e i)
  intro i
  obtain ⟨le,eq⟩ := subtract facts R l i
  simp only [got,z,if_neg (not_lt.mpr le)]
  have out := e (add R l i)
  rwa [eq] at out

local notation "D₀" => frozen W f facts
local notation "dist" => sub R (program pr_number R r) (program pr_number R a)
variable {f}

/-- Here h is the sender word truncated after the child, without
promoting any intermediate name in the artificial inserted copy. The
actual insertion and its upper bound are constructed internally. -/
theorem Ancestor.cover (anc : Ancestor f x y) (c : Chart G (axis W) (Update f) F)
    (dy : M.upper y (domain W F f)) (ex : G.col x G.zero = mother G s r e)
    (ey : G.col y G.zero = mother G s a g) (hx : (D₀).Whole R (G.col x G.zero) r n u)
    (hy : (D₀).Whole R (G.col y G.zero) a n b)
    (hv : Legal D₀ v) (hh : Legal D₀ h) (upper : ¬(D₀).Lt v h)
    (original : ∀ i, G.col h (add R l i) = G.col b (R.S i))
    (base : ¬(D₀).Lt v (G.col z G.zero)) (last' : (D₀).Lt v (G.col z k))
    (mem : ∀ i, i ≤ k → Legal D₀ (G.col z i))
    (trace : ∀ i, i < k → G.col u R.zero = G.col (G.col z i) R.zero ∧
      (∀ j, j < l → G.col h j = G.col (G.col z (G.succ i)) j) ∧
      ∀ j, shift G R dist (G.col (G.col z i) (R.S j))
        (G.col (G.col z (G.succ i)) (add R l j))) : Cover D₀ R dist u v := by
  have hu : Legal D₀ u := fun i => by rw [hx]; exact (D₀).letterMem ..
  obtain ⟨w,hw,p,m'⟩ := insertExists (f:=f) facts hu hh (dist) l
  refine ⟨l,w,z,k,hw,?_,base,last',mem,?_⟩
  · intro lt
    rcases anc.truncated facts c dy ex ey hx hy p m' original with eq|step'
    · exact upper (eq ▸ lt)
    exact upper ((lexOrder D₀).trans _ _ _ hv hw hh lt step')
  intro i hi
  obtain ⟨o,t',step'⟩ := trace i hi
  exact ⟨o,fun j le => (p _ le).trans (t' _ le),fun j => ⟨m' j,step' j⟩⟩

end
end R5TRPrice
