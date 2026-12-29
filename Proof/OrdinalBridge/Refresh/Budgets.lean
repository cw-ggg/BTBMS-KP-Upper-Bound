import OrdinalBridge.Refresh.SecondFailure

/-! Allow the auxiliary prices to mix finite ordinal arithmetic, whole
families of retained columns, and TBMS Fair orders of previously funded
levels. No bound is imposed on the number of such changes between moves. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair.Refresh.Second
open OmegaY YNext.TreeBook Incoming Ordinal
open OrdinalBridge.FairSeed (two two_bounds)
open OrdinalBridge.LocalStatic (Closed cofinal Many)
open OrdinalBridge.TbmsLower.Higher.Multi.Relift (Covered Fan many_fan cover_bound final_window finalPoint)
open IBLP (Diagram)
open IBLP.Shift (R)
open scoped Ordinal
noncomputable section
variable {a b β : Ordinal.{0}} {k : ℕ}

/-- An arbitrary fan may be used as a leaf. `limit` admits a whole family
of continuations at once, with a common input bound but no common base. -/
inductive Budget (a : Ordinal.{0}) : Ordinal.{0} → Prop
  | base : Budget a a
  | leaf {V : Diagram} : Fan a V → Budget a (R V)
  | down {x y : Ordinal.{0}} : Budget a x → y ≤ x → Budget a y
  | add {x y : Ordinal.{0}} : Budget a x → Budget a y → Budget a (x+y)
  | mul {x y : Ordinal.{0}} : Budget a x → Budget a y → Budget a (x*y)
  | power {x : Ordinal.{0}} : Budget a x → Budget a (ω^x)
  | limit {x : Ordinal.{0}} {I : Type} {f : I → Diagram} :
      Budget a x → (∀ i, Covered x (f i)) → Budget a (⨆ i, R (f i))
  | fair {L : ℕ → ℕ → Prop} [IsWellOrder ℕ L] [IsWellOrder ℕ (TBMS.PTO.Fair.Lt L)] :
      Budget a (type L) → Budget a (type (TBMS.PTO.Fair.Lt L))

theorem fair_lt (c : Closed β) {L : ℕ → ℕ → Prop} [IsWellOrder ℕ L]
    [IsWellOrder ℕ (TBMS.PTO.Fair.Lt L)] (h : type L < β) : type (TBMS.PTO.Fair.Lt L) < β := by
  have a : ω ≤ type L := by
    have e := (Ordinal.card_type L).trans Cardinal.mk_nat
    simpa only [e,Cardinal.ord_aleph0] using (Cardinal.ord_card_le (type L))
  obtain ⟨M,w,Y,o,f,eq,l,⟨V⟩⟩ := c.2 _ a h
  obtain ⟨e⟩ := type_eq.mp eq.symm
  obtain ⟨d⟩ := TBMS.PTO.Fair.embed (TBMS.PTO.Static.restrict V e.toRelEmbedding)
  exact d.ordinal_type_le.trans_lt l

theorem Budget.bound (c : Closed β) (l : a < β) (f : ∀ {V}, Fan a V → R V < β)
    (h : Budget a b) : b < β := by
  have add := isPrincipal_add_omega0_opow β
  have mul := isPrincipal_mul_omega0_opow_opow β
  rw [c.1] at add
  rw [c.1,c.1] at mul
  induction h with
  | base => exact l
  | leaf u => exact f u
  | down _ t ih => exact t.trans_lt ih
  | add _ _ i j => exact add i j
  | mul _ _ i j => exact mul i j
  | power _ i => exact ((isNormal_opow one_lt_omega0).strictMono i).trans_eq c.1
  | limit _ p ih =>
    obtain ⟨δ,u,g⟩ := cover_bound c.1 c.2 ih
    exact (Ordinal.iSup_le_iff.mpr fun i => g (p i)).trans_lt u
  | fair _ ih => exact fair_lt c ih

theorem many_uniform (m : Many β) (l : a < β) : ∃ δ < β, ∀ {x}, Budget a x → x < δ := by
  obtain ⟨u,v,f⟩ := many_fan m l
  obtain ⟨δ,w,t,c⟩ := m _ (max_lt l v)
  obtain ⟨m,n⟩ := max_lt_iff.mp w
  exact ⟨δ,t,fun h => h.bound c m (fun p => (f p).trans_lt n)⟩

theorem uniform (l : a < two (k+1)) : ∃ δ < two (k+1), ∀ {x}, Budget a x → x < δ :=
  many_uniform (fun _ => cofinal) l

variable {S : Type} {q : Frame → ℕ} {c : Quota (game (k+1))} {t : S}

theorem residual (s : Controller c q S) (h : s.atPoint t = origin (k+1))
    (l : a < two (k+1)) (p : ∀ i, Budget a (s.price i)) :
    s.height t = two (k+1) ∧ ∃ i, s.fail i t ∧ ∀ {x}, Budget a x → x < s.height i := by
  obtain ⟨δ,d,g⟩ := uniform l
  have cap (i) : s.price i ≤ δ := (g (p i)).le
  have e : s.initial t = two (k+1) := by rw [Controller.initial,h];exact Quota.higher q k c
  have u := d.trans_eq e.symm
  have f : ω ^ s.initial t = s.initial t := by rw [e];exact (two_bounds _).2.2.1
  obtain ⟨i,m,r⟩ := s.overshoot cap u f
  exact ⟨(s.exact_height cap u f).trans e,i,m,fun v => (g v).trans r⟩

theorem final_obstruction {c : Quota (game 1)} (s : Controller c q S) (h : s.atPoint t = origin 1)
    (p : ∀ i, Budget (R finalPoint) (s.price i)) :
    s.height t = two 1 ∧ ∃ i, s.fail i t ∧ R finalPoint < s.height i ∧
      ∀ {x}, Budget (R finalPoint) x → x < s.height i := by
  obtain ⟨e,i,m,g⟩ := residual s h final_window.2.2.2.1 p
  exact ⟨e,i,m,g .base,g⟩

theorem omega (q : Frame → ℕ) (c : ∀ k, Quota (game (k+1))) {S : ℕ → Type}
    (s : ∀ k, Controller (c k) q (S k)) (t : ∀ k, S k)
    (h : ∀ k, (s k).atPoint (t k) = origin (k+1)) (a : ℕ → Ordinal.{0})
    (l : ∀ k, a k < two (k+1)) (p : ∀ k i, Budget (a k) ((s k).price i)) :
    PTO.omegaType = ⨆ k, (s k).height (t k) := by
  rw [Quota.omega q c]
  exact iSup_congr fun k => (Quota.higher q k (c k)).trans (residual (s k) (h k) (l k) (p k)).1.symm

#print axioms fair_lt
#print axioms Budget.bound
#print axioms many_uniform
#print axioms uniform
#print axioms residual
#print axioms final_obstruction
#print axioms omega
end
end WeakRelay.LinkFair.Refresh.Second
