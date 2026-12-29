import R5NewClockTransfer
import R5UpperKBStandard
import R5UpperSeedsRanks

/-! 同一受检树的内部头。程序对是标准数即足够，证明票、状态和边证书
均可为非标准数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
noncomputable section
namespace R5NewClock
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Sentence R5AdmissibleRoot R5UpperKB.Machine
open R5AdmissibleDomain (S)
variable {M : Model} {c : Checker} (C : Parts c) {d : Option ℕ} {r : ℕ}

theorem noPath (B : Local.Ground M) (s : RealClock.Scheme B) (w : R5AdmissibleDomain.HasW B)
    (pr : Proofs c S) (a : ∃ p, c.verify p (Nat.pair (d.elim 0 Nat.succ) r)) :
    ¬∃ P, Reals M P ∧ Descent.Path M.pred (Descent.restrict M.pred d r) P := by
  have v := (lift_back M _).mp (OneY.PairPTO.ACA.Second.sound ((pr d r).mp a)
    (base_back B.ar.model) (R5AdmissibleDomain.validates B s w))
  obtain ⟨X,t⟩ := B.ar.model.existsSet
  exact fun q => v (fun _ => B.zero) (fun _ => X) (fun _ => t)
    ((Descent.descending_real d r).mpr q)

theorem facts (t : History.TrueArithmetic M) : R5UpperSeeds.Facts M := by
  intro f
  apply (f.valid M).mp
  apply t
  have p : f.sentence.firstOrder := by
    simp [R5UpperSeeds.Fact.sentence,Formula.all,Formula.firstOrder]
  exact ⟨p,fun σ => (Formula.forget_real _ p standard (fun _ => True) (fun _ => False) σ
    (fun _ _ => False)).mp (by simpa [R5UpperSeeds.Fact.sentence,Formula.real_all,
      Formula.Real] using f.trueOnN)⟩

variable [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {h x y b : M.N} {e : ℕ}

theorem ticket (t : History.TrueArithmetic M) (a : Pass R C h)
    (v : R.right h = num R.toRaw e) : ∃ p, c.verify p e := by
  by_contra no
  have u := Raw.PR.id.rel (R5UpperSeeds.Codes.numeral e) C.head.ns
  have z := R5UpperSeeds.transfer (facts t) R u.neg (by
    intro i
    rw [show RawModel.standardModel.toRaw = Raw.standardModel from rfl,num_nat]
    exact fun k => no ⟨i,by simpa [accepts] using (std_test C.head i e).mp k⟩) (R.left h)
  exact z (v ▸ a)

def edgeLaw (k : ℕ) (d : Option ℕ) (r : ℕ) : Formula :=
  .imp (.rel k 0 1) (.imp (.rel Raw.fstIndex 1 2) (.imp (.rel Raw.sndIndex 1 3)
    (Descent.edge d r 2 3)))

theorem edge_true {k : ℕ} (ok : ∀ a b, standard k a b →
    Descent.restrict standard d r b.unpair.1 b.unpair.2) : numberTruth (edgeLaw k d r) := by
  have p : (edgeLaw k d r).firstOrder := by
    cases d <;> simp [edgeLaw,Descent.edge,Descent.domain,Formula.imp,Formula.firstOrder]
  refine ⟨p,fun σ => ?_⟩
  apply (Formula.forget_real _ p standard (fun _ => True) (fun _ => False) σ
    (fun _ _ => False)).mp
  simp only [edgeLaw,Formula.real_imp,Formula.Real,Raw.standardModel.fst_graph,
    Raw.standardModel.snd_graph,Descent.edge_real]
  intro t l u
  rw [l,u]
  exact ok _ _ t

theorem edge_transfer (t : History.TrueArithmetic M) (m : Numeric M)
    (v : R.right h = num R.toRaw (Nat.pair (d.elim 0 Nat.succ) r)) (a : Cert R C h x y b) :
    Descent.restrict M.pred d r x y := by
  let e := Nat.pair (d.elim 0 Nat.succ) r
  let p := Raw.PR.id.left.left
  have j := (p.right.eq (R5UpperSeeds.Codes.numeral e)).and
    (pr_certTest C p Raw.PR.id.right.left Raw.PR.id.right.right Raw.PR.id.left.right)
  obtain ⟨k,_,l⟩ := j
  have read {N : Type} [LinearOrder N] [Zero N] {V : ℕ → N → N → Prop}
      (U : RawModel V) (s z : N) : V (indexOf k) s z ↔
        U.right (U.left s) = num U.toRaw e ∧
        Cert U C (U.left s) (U.left z) (U.right z) (U.right s) := by
    erw [U.test,l]
    simp only [U.left_pair,U.right_pair]
  have law : numberTruth (edgeLaw (indexOf k) d r) := by
    apply edge_true
    intro s z g
    obtain ⟨eq,cert⟩ := (read RawModel.standardModel _ _).mp g
    rw [show RawModel.standardModel.toRaw = Raw.standardModel from rfl,num_nat] at eq
    have u := (cert_iff _ _ _).mp ⟨_,(cert_std C _ _ _ _).mp cert⟩
    change (RawModel.standardModel.left s).unpair.2 = e at eq
    unfold edge dom tag rel at u
    rw [eq] at u
    cases d <;> simp [e] at u <;> exact u
  let σ : ℕ → M.N := fun
    | 0 => R.pair h b
    | 1 => R.pair x y
    | 2 => x
    | _ => y
  obtain ⟨X,q⟩ := m.existsSet
  have w := t _ law σ (fun _ => X) (fun _ => q)
  simp only [edgeLaw,Formula.real_imp,Formula.Real,Descent.edge_real,σ,read R,
    R.fst_graph,R.snd_graph,R.left_pair,R.right_pair] at w
  exact w ⟨v,a⟩ trivial trivial

theorem nonstandard (pr : Proofs c S) (B : Local.Ground M) (s : RealClock.Scheme B)
    (w : R5AdmissibleDomain.HasW B) (t : History.TrueArithmetic M) (a : Pass R C h)
    {P : M.N → Prop} (p : Reals M P)
    (u : Descent.Path M.pred (fun x y => ∃ b, Cert R C h x y b) P) :
    ∀ e, R.right h ≠ num R.toRaw e := by
  intro e v
  obtain ⟨b,i⟩ := ticket C R t a v
  let k := Nat.pair b e
  have l : Nat.pair ((dom k).elim 0 Nat.succ) (rel k) = e := by
    simpa [k] using recode_head k
  refine noPath B s w pr (d:=dom k) (r:=rel k) ⟨b,l.symm ▸ i⟩ ⟨P,p,?_⟩
  intro j
  obtain ⟨x,xj,q,n,y,f,yn,z,g⟩ := u j
  exact ⟨x,xj,q,n,y,f,yn,edge_transfer C R t B.ar.model (by rw [l]; exact v) g⟩

end R5NewClock
