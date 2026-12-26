import R5TranslateLeaves

/-! 将三种原叶加到一份已有的标准证明开头，再对原头检验取非标准实例。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateLeaves.Examples
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperTranslation R5UpperKB.Machine
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct
open R5UpperChecker R5AdmissibleModel R5UpperKB Encodable GapStudy.ThreeSort.Arithmetic
open R5UpperTruth (Frame)
noncomputable section
local notation "M" => RawModel.standardModel

variable {α : Type} [LinearOrder α] [_root_.Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)

def a (k : ℕ) : Line := (liftFormula (paAt (k+1)),k+1,0,.eq 0 0,.eq 0 0)
def b (k : ℕ) : Line := (liftFormula (inductionOn lessIndex),k,0,.eq 0 0,.eq 0 0)
def c (k : ℕ) : Line := (.eq k k,k,0,.eq 0 0,.eq 0 0)

theorem prefix_checked (k : ℕ) : Checked [c k,b k,a k] :=
  ⟨.inr (.inr (.inl (.inr (.inl rfl)))),⟨.inl (.inr (.inl rfl)),⟨.inl (.inl rfl),trivial⟩⟩⟩

def Example (e : ℕ) (k h : α) :=
  let u := slot R h (num R 0)
  let v := slot R h (num R 1)
  let w := slot R h (num R 2)
  Check R h ∧ R.right h = num R e ∧ num R 2 < top R h ∧
  Run R (leafTest pr_number) u ∧ X R u = R.S k ∧ R.left u = PAWord.liftP.val R (inst R k) ∧
  Run R (leafTest pr_number) v ∧ X R v = k ∧ R.left v = PAWord.ind.get R v ∧
  Run R (leafTest pr_logic) w ∧ X R w = k ∧ R.left w = R.pair (num R 0) (R.pair k k)

theorem pr_examples (e : ℕ) : Raw.PRPred (fun r z => Example r e (r.left z) (r.right z)) := by
  have k := Raw.PR.id.left
  have h := Raw.PR.id.right
  have u := pr_slot h (pr_num 0)
  have v := pr_slot h (pr_num 1)
  have w := pr_slot h (pr_num 2)
  have au := u.left.eq (PAWord.liftP.pr.comp ((PAWord.sentence T.id.l T.id.r).pr.comp k))
  have av := v.left.eq (PAWord.ind.pr.comp v)
  have aw := w.left.eq ((pr_num 0).pair (k.pair k))
  have cw := (pr_run (leafTest pr_logic) w).and ((w.right.left.eq k).and aw)
  have cv := (pr_run (leafTest pr_number) v).and ((v.right.left.eq k).and (av.and cw))
  have cu := (pr_run (leafTest pr_number) u).and ((u.right.left.eq k.succ).and (au.and cv))
  exact (pr_check.pre h).and ((h.right.eq (pr_num e)).and
    (((pr_num 2).lt (countProg.pr.comp h)).and cu))

theorem proj (p : Line) : (M).left (encode p) = formulaCode p.1 := by
  rcases p with ⟨p,a⟩
  rw [proj₁,encode_prod_val,tag,Nat.unpair_pair]; rfl

theorem ind (z : ℕ) : PAWord.ind.get M z = formulaCode (liftFormula (inductionOn lessIndex)) :=
  PAWord.lit_get _ _

theorem pa (k : ℕ) : PAWord.liftP.val M (inst M k) = formulaCode (liftFormula (paAt (k+1))) := by
  have e : inst M k = formulaCode (paAt (k+1)) := by rw [inst,PAWord.sentence_std]; rfl
  rw [e,Prog.std,read_code]

theorem projX (p : Line) : X M (encode p) = p.2.1 := by
  rcases p with ⟨p,x,l⟩
  rw [X,proj₁,proj₂,encode_prod_val,tag,val,Nat.unpair_pair,encode_prod_val,Nat.unpair_pair]; rfl

theorem run_leaf {P : Aux → Formula → Prop} (p : PrimrecRel P) (u : Line) (h : P u.2 u.1) :
    Run M (leafTest p) (encode u) := by
  apply (run_std _ _).mpr
  simp only [encodek,Option.getD_some]; exact h

theorem prefix_std {e : ℕ} (proof : Has (last e)) (k : ℕ) : ∃ h, Example M e k h := by
  obtain ⟨z,l,t⟩ := proof
  let p := (z,l ++ [c k,b k,a k])
  let h := Nat.pair (encode p) e
  have hp : payload (tag h) = p := by simp only [payload,h,tag,Nat.unpair_pair,encodek,Option.getD_some]
  have hh : Check M h := by
    apply (check_std _).mpr
    change checker.verify (tag h) (val h)
    simp only [tag,val,h,Nat.unpair_pair]
    exact (verify_encode _ _ _).mpr (R5UpperChecker.append t (prefix_checked k))
  have rows : ∃ tail, allRows h = a k :: b k :: c k :: tail := by
    rw [allRows_std,hp]
    simp [p]
  obtain ⟨tail,eq⟩ := rows
  have t2 : 2 < top M h := by
    rw [top_std,hp]; simp [p]
  have e₁ : slot M h 0 = encode (a k) := by rw [slot_std,eq]; rfl
  have e₂ : slot M h 1 = encode (b k) := by rw [slot_std,eq]; rfl
  have e₃ : slot M h 2 = encode (c k) := by rw [slot_std,eq]; rfl
  refine ⟨h,hh,?_,by rw [num_std]; exact t2,?_⟩
  · rw [proj₂,num_std]; simp [h,val]
  simp only [num_std,e₁,e₂,e₃]
  exact ⟨run_leaf pr_number (a k) (.inl rfl),projX (a k),(proj (a k)).trans (pa k).symm,
    run_leaf pr_number (b k) (.inr (.inl rfl)),projX (b k),(proj (b k)).trans (ind _).symm,
    run_leaf pr_logic (c k) (.inr (.inl rfl)),projX (c k),proj (c k)⟩

theorem large_prefix (hp : PairLaw R) (ns : ∃ v, Large R v) {e : ℕ} (p : Has (last e)) :
    ∃ m h, Large R m ∧ Example R e (R.pair m m) h := by
  have pr : Raw.PRPred (fun r z => Example r e (r.pair (r.left z) (r.left z)) (r.right z)) := by
    refine ((pr_examples e).pre ((Raw.PR.id.left.pair Raw.PR.id.left).pair Raw.PR.id.right)).of_iff ?_
    intro N l z W r i
    simp only [r.left_pair,r.right_pair]
  have ok (k : ℕ) : ∃ h,
      Example M e ((M).pair ((M).left (Nat.pair k h)) ((M).left (Nat.pair k h)))
        ((M).right (Nat.pair k h)) := by
    simp only [proj₁,proj₂,tag,val,Nat.unpair_pair]
    exact prefix_std p _
  have v : ∃ m, Large R m ∧ ∃ h,
      Example R e (R.pair (R.left (R.pair m h)) (R.left (R.pair m h))) (R.right (R.pair m h)) := by
    rcases window R hp pr ok with all|⟨b,k,_,before⟩
    · obtain ⟨a,i⟩ := ns
      exact ⟨a,i,all a⟩
    obtain ⟨a,i,j⟩ := large_before R k
    exact ⟨a,i,before a j⟩
  obtain ⟨m,t,h,u⟩ := v
  rw [R.left_pair,R.right_pair] at u
  exact ⟨m,h,t,u⟩

variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
  [LinearOrder (N L)] [_root_.Zero (N L)] (A : RawModel (E L)) {F : Frame L}
  {G : L.M} (J : F.Context G)

/-- 同一原通过头含两份实译真叶，同时含有两个程序参数都非标准的原算术叶。 -/
theorem actual (ns : ∃ v, Large A v) {e : ℕ} (p : Has (last e))
    (σ : N L → Obj V) (inRange : ∀ i, Mem (inL V) (σ i) J.n) :
    ∃ m h, Large A m ∧ Accepted L D h ∧ Example A e (A.pair m m) h ∧
      OpenRaw A (slot A h (num A 0)) ∧
      Realized A J (slot A h (num A 1)) ∧
      (∃ f, R5TruthScheme.Number (inL V) J.n f (J.σ 0) (J.σ 1) ∧ TrueAt J f) ∧
      ∃ f, ReflAt A J σ (slot A h (num A 2)) f ∧ TrueAt J f := by
  obtain ⟨m,h,k,r⟩ := large_prefix A (layer_pair A) ns p
  have r₀ := r
  obtain ⟨a,_,_,_,x,t,_,_,j,_,y,l⟩ := r₀
  have g : Large A (A.pair m m) := by
    have u := left_small A (A.pair m m)
    rw [A.left_pair] at u
    exact fun n => lt_of_lt_of_le (k n) u
  have i := induction A J j
  refine ⟨m,h,k,(accepted L A _).mpr a,r,⟨_,g,x,t⟩,i.1,i.2,refl A J σ (inRange _) ?_⟩
  rw [y]; exact l

end
end R5TranslateLeaves.Examples
