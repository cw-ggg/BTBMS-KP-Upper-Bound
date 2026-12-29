import R5KBandsForceArena
set_option autoImplicit false
noncomputable section
namespace R5KBandsForce
open OmegaY.PTO OmegaY.PTO.Gap OmegaY.PTO.Gap.Comp OmegaY.PTO.Gap.Comp.Setup
open R5KWorlds (NumF)
open R5KFairCompile (D OrderD Inc)
open R5KLowerRestart.FairRun (graph)
open R5KLowerGap (Valuation Arena J)
variable {K r m L i : ℕ} {S : Aux.Signature K r m}
  {e : ℕ → ℕ} {V : Valuation → Valuation} {Q R : Declared.Order}

theorem closed [o : OrderD] (L : ℕ) (read : ∀ ρ, Reading o e ρ (V ρ)) (codes : Codes Q R e)
    (proof : Aux.Refute (Aux.theory S) (Aux.target R.full)) :
    (arena o S L e V).ClosedAt (Inc o) Q 0 := by
  intro ρ i z _ p num bad
  have no := fill_loss (B:=z.B) (read ρ) z.w
  have pay := Board.Pay.replace (B:=z.B) p {j | Inc o z.w.b < V ρ j}
  exact close (codes.localAt i) (T:=z.B.setup (V ρ)) proof (pay.all (V ρ)) no (member no num.1) bad.1

def level (K r : ℕ) := K+1+2*(r+5)

theorem startOne (o : OrderD) (e : ℕ → ℕ) (V : Valuation → Valuation)
    (depth : ∀ j, (S.body j).shape.depth ≤ L) (space : 20 ≤ L)
    (p v : D) (h : graph.edge (J 1) p.val v.val) (i : ℕ) :
    ∃ z : Seat S L, (arena o S L e V).endAt z = v ∧ (arena o S L e V).nums z = {i} ∧
      (arena o S L e V).pay 9 z := by
  let W := Native.make (K+1) (r+5) p v h
  obtain ⟨A⟩ := Anchors.frame (saturate W) 10
  let B : Board S L := ⟨saturate W,saturated W,A,depth,space⟩
  let w := (B.setup 0).initial (e i)
  have site : w.Site B.W.p := ⟨⟨B.A.small,by simp [w,initial]⟩,Finset.mem_insert_self ..⟩
  exact ⟨⟨B,w,{i}⟩,rfl,rfl,le_rfl,_,site,B.W.start (Nat.lt_succ_self (r+4))
    (Anchors.constant_fits K ((B.A.below _).trans B.A.small).le)⟩

theorem start (o : OrderD) (e : ℕ → ℕ) (V : Valuation → Valuation)
    (depth : ∀ j, (S.body j).shape.depth ≤ L) (space : 20 ≤ L)
    (p v : D) (h : graph.edge (J (level K r)) p.val v.val) (i : ℕ) :
    ∃ z : Seat S L, (arena o S L e V).endAt z = v ∧ (arena o S L e V).nums z = {i} ∧
      (arena o S L e V).pay 9 z :=
  startOne o e V depth space p v (R5KFairCompile.lower h (by unfold level; omega)) i

theorem scriptAt (o : OrderD) (l : Q.full.otp + Ordinal.omega0 ≤ R.full.otp)
    (proof : Aux.Refute (Aux.theory S) (Aux.target R.full)) :
    ∃ (W : Type) (A : Arena D W), A.Rules (Inc o) ∧ A.ClosedAt (Inc o) Q 0 ∧
      ∀ p v : D, p < v → graph.edge (J (level K r)) p.val v.val →
        ∀ i, ∃ w, A.endAt w = v ∧ A.nums w = {i} ∧ A.pay 9 w := by
  letI := o
  obtain ⟨e,c⟩ := room l
  choose V read using c.read o
  let L := max 20 (Finset.univ.sup fun i => (S.body i).shape.depth)
  have depth (i) : (S.body i).shape.depth ≤ L :=
    le_trans (Finset.le_sup (f:=fun i => (S.body i).shape.depth) (Finset.mem_univ i))
      (le_max_right _ _)
  exact ⟨_,arena o S L e V,rules S L read,closed L read c.toCodes proof,
    fun p v _ h => start o e V depth (le_max_left _ _) p v h⟩

theorem compile (o : OrderD) (l : Q.full.otp + Ordinal.omega0 ≤ R.full.otp)
    (proof : Aux.Refute (Aux.theory S) (Aux.target R.full)) : graph.Script o Q := by
  obtain ⟨W,A,h,c,s⟩ := scriptAt o l proof
  exact ⟨W,A,h,level K r,0,c,s⟩

#print axioms scriptAt
#print axioms compile
end R5KBandsForce
