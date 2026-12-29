import R5KForestUniformProof

/-! 停机前恒读最小点，命中后从零起读原行。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace R5KForestUniform
open OneY.PairPTO OneY.PairPTO.ACA Calibration Second Geo OmegaY.PTO Gap
open Thin Reduct GapStudy.Separation Ordinal R5KFullRoute R5KUniformSource
open Nat.Partrec (Code)
open scoped Classical Ordinal

variable {N : Type} {W : ℕ → N → N → Prop} {T U : Presentation}

theorem curry_inj (d : Code) : Function.Injective d.curry := by
  intro i j e
  have q := (Code.pair.inj (Code.comp.inj e).2).1
  let R := RawModel.standardModel
  have a := R5KSeedSource.constant R i 0
  have b := R5KSeedSource.constant R j 0
  rw [q] at a
  have u := R.functional _ _ _ _ a b
  change Sentence.num Raw.standardModel i = Sentence.num Raw.standardModel j at u
  simpa only [Sentence.num_nat] using u

theorem uniform (h : NoSearch T.index) (p : provable (Declared.ofFull T))
    {f : ℕ → ℕ → ℕ} (pr : Primrec₂ f) : ∃ V : ℕ → Presentation,
      Primrec (fun e => (V e).index) ∧ Function.Injective (fun e => (V e).index) ∧ ∀ e, NoSearch (V e).index ∧
      provable (Declared.ofFull (V e)) ∧ (V e).lt = refined T (f e) := by
  obtain ⟨c,k,hc⟩ := compile_primrec (Primrec.nat_iff.mp (pr.comp
    (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair)))
  obtain ⟨d,a,r⟩ := compile h c k
  have eq (n : ℕ) : Pull c k n (indexOf T.index) RawModel.standardModel = refined T (f n) := by
    have g : (fun i : ℕ => reader c k RawModel.standardModel
        (RawModel.standardModel.pair (R5KSeedSource.num RawModel.standardModel n) i)) = f n := by
      funext i
      let R := RawModel.standardModel
      have q : R.run c (R.pair (R5KSeedSource.num R n) i) (f n i) := by
        change f n i ∈ c.eval (Nat.pair (Sentence.num Raw.standardModel n) i)
        rw [Sentence.num_nat,hc,Nat.unpair_pair]; exact Part.mem_some _
      exact ((R.run_iff (R.total c k _).choose_spec).mp q).symm
    unfold Pull
    rw [g,standard_order,standard_less]
  let V (n : ℕ) : Presentation := ⟨d.curry n,refined T (f n),by
    have l := (r n).2
    rw [eq] at l
    exact l,ordered _ _⟩
  exact ⟨V,Code.primrec₂_curry.comp (Primrec.const d) Primrec.id,curry_inj d,
    fun n => ⟨a.curry n,pull_proof p c k n (r n).1,rfl⟩⟩

def hit (e i : ℕ) := Code.evaln i (Denumerable.ofNat Code e) (Nat.pair e e) = some 1

theorem hit_pr : PrimrecRel hit :=
  standard_test.comp (((Primrec.fst.pair (Primrec.fst.pair Primrec.fst))).pair Primrec.snd)

theorem hit_up {e i j : ℕ} (h : hit e i) (l : i ≤ j) : hit e j := Code.evaln_mono l h

def clock (e : ℕ) : ℕ → ℕ := Nat.rec 0 fun i a => if hit e i then a+1 else 0

def read (m e i : ℕ) := if hit e i then clock e i else m

theorem read_pr (m : ℕ) : Primrec₂ (read m) := by
  let g (e : ℕ) (p : ℕ × ℕ) := if hit e p.1 then p.2+1 else 0
  have hg : Primrec₂ g := Primrec₂.mk (Primrec.ite
    (hit_pr.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0))
  have q : Primrec₂ clock := Primrec.nat_rec (Primrec.const 0) hg
  exact Primrec₂.mk (Primrec.ite hit_pr q (Primrec.const m))

theorem shift {e : ℕ} (h : standard e e e) (m : ℕ) : ∃ t,
    (∀ i < t, read m e i = m) ∧ ∀ i, read m e (t+i) = i := by
  have a : ∃ i, hit e i := h
  let t := Nat.find a
  have below {i : ℕ} (l : i < t) : ¬hit e i := Nat.find_min a l
  have up (i) : hit e (t+i) := hit_up (Nat.find_spec a) (Nat.le_add_right _ _)
  refine ⟨t,fun i l => if_neg (below l),fun i => ?_⟩
  rw [read,if_pos (up i)]
  induction i with
  | zero =>
    rw [add_zero]
    cases b : t with
    | zero => rfl
    | succ n =>
      change (if hit e n then clock e n + 1 else 0) = 0
      exact if_neg (below (by omega))
  | succ i ih =>
    change (if hit e (t+i) then clock e (t+i) + 1 else 0) = i+1
    rw [if_pos (up i),ih]

theorem quiet {e : ℕ} (h : ¬standard e e e) (T : Presentation) (m : ℕ) :
    refined T (read m e) = (· < ·) := by
  have v (i : ℕ) : read m e i = m := if_neg (fun h' => h ⟨i,h'⟩)
  funext i j
  exact propext (by simp only [refined,refineBy,v,T.wo.wf.irrefl.irrefl m,false_or,true_and])

end R5KForestUniform
