import R5KHostForestAttach

/-! 首次超出旧范围的完整块，及其后可继续消费的另一整块。 -/
set_option autoImplicit false
noncomputable section
namespace R5KHostForest
open OneY.PairPTO OneY.PairPTO.ACA Calibration OmegaY.PTO.Gap Ordinal
open R5KFullRoute R5KUniformSource R5KFairOrdinary
open R5KLowerGap (fourth)
open R5KWideTransfer (Game Step count iff_game)
open R5TRExtraComplete (globalWO)
open scoped Classical Ordinal

variable {a b n : ℕ} {x : O} {T : Presentation} {E : BTBMS.Std}

abbrev old := M * ω
abbrev ready := R5KWideSeed.top

theorem wide : ω < A ∧ A < old ∧ old ≤ count ready := by
  letI := o
  exact ⟨R5KHostAddress.high.trans_le (min_le_right ..),
    (typein_lt_type _ _).trans (mass_lt.trans R5KWideSeed.margin),Wire.stack_le⟩

theorem omega_le (U : Presentation) : ω ≤ U.otp := by
  letI := U.wo
  by_contra! h
  obtain ⟨i,e⟩ := lt_omega0.mp h
  have v := congrArg Ordinal.card (show type U.lt = i from e)
  rw [card_type,Cardinal.mk_nat,card_nat] at v
  exact Cardinal.natCast_lt_aleph0.ne v.symm

theorem lowOutside (k : NoSearch T.index) (l : T.otp = ω) :
    ¬R5KHostAddress.Approved (stamp n T.index) := by
  rintro ⟨_,P,U,s,_,e⟩
  have g : indexOf (Raw.bit T.index) = indexOf (Raw.bit U.index) := by
    simpa only [stamp,R5KSeedSource.tag,Nat.unpair_pair] using e
  have eq : T.lt = U.lt := by
    rw [← standard_order T,← bitRelation _ k,g,bitRelation _ s.plain,standard_order]
  letI := T.wo
  letI := U.wo
  have w : U.otp = T.otp := type_eq.mpr ⟨⟨Equiv.refl _,fun {i j} =>
    by change T.lt i j ↔ U.lt i j; rw [eq]⟩⟩
  exact ((omega_le P).trans_lt s.growth).ne (w.trans l).symm

abbrev lastFamily := family (x:=ω) le_rfl (R5KBandsAudit.large.trans R5KStrictFinal.strict)

theorem Family.atTicket (f : Family x) (h : test (f.label n)) : massAt (f.label n) = x :=
  (mass_stamp f.ns h).trans f.size

theorem Family.later (f : Family x) (k : ℕ) : ∃ n, k < f.label n ∧ test (f.label n) := by
  obtain ⟨m,_,l,_,v,_⟩ := f.late k
  exact ⟨m,l,v⟩

def Paired (a b : ℕ) := ∃ Q, SourceTree Q ∧ Q.rel = host.rel ∧ Placed fourth Q (mark a) ∧
    Game fourth Q ∧ ∀ i, inside Q i ↔ inside host i ∧
      ((key i < a ∧ repeatable budget (key i) ∨ key i = a) ∨ key i = b)

theorem finish (v : test a) (h : massAt a ≤ budget) :
    ∀ n, a < lastFamily.label n → test (lastFamily.label n) →
      ¬R5KHostAddress.Approved (lastFamily.label n) ∧ Paired a (lastFamily.label n) :=
  fun _ l p => ⟨lowOutside lastFamily.ns lastFamily.size,attach v h p l (lastFamily.atTicket p)⟩

/-- 无条件例子。两个完整的未获准标签可以位于任意晚段。 -/
theorem fresh (k : ℕ) : ∃ a b, k < a ∧ a < b ∧ test a ∧ test b ∧
    ¬R5KHostAddress.Approved a ∧ ¬R5KHostAddress.Approved b ∧ Paired a b := by
  obtain ⟨i,v,p⟩ := lastFamily.later k
  obtain ⟨j,w,q⟩ := lastFamily.later (lastFamily.label i)
  have u := (((wide.1.trans wide.2.1).trans_le wide.2.2).trans gain).le
  exact ⟨_,_,v,w,p,q,lowOutside lastFamily.ns lastFamily.size,
    finish p ((lastFamily.atTicket p).le.trans u) j w q⟩

theorem past (h : A < κ) : old < κ := by
  have p := isPrincipal_add_omega0_opow (epsilonAbove A)
  rw [epsilonAbove_fixed] at p
  apply R5KWideSeed.spectrum
  rw [ordinary.2.2.2.2.2.2.1]
  exact (p (epsilonAbove_lt _) ((one_lt_omega0.trans wide.1).trans (epsilonAbove_lt _))).trans
    (R5KClosure.jump h)

theorem next_lt (h : x < κ) : Order.succ x < κ :=
  (Order.succ_le_iff.mpr (epsilonAbove_lt x)).trans_lt (R5KClosure.jump h)

/-- 可取 x = old 或 count ready。后一个选择连 ready 全域应答也越过。 -/
theorem escape (lo : old ≤ x) (hi : x ≤ count ready) (h : x < κ) :
    ∃ f : Family (Order.succ x), ∀ n, test (f.label n) →
      ¬R5KHostAddress.Approved (f.label n) ∧
      (∃ s : Piece (f.label n), s.seq.otp = Order.succ x ∧ ¬R5KWideSeed.Joint.Plays s.seq ∧
        (x = count ready → ¬Game ready s.seq)) ∧
      ∀ j, f.label n < lastFamily.label j → test (lastFamily.label j) →
        Paired (f.label n) (lastFamily.label j) := by
  have u := (lo.trans_lt (Order.lt_succ x))
  let f := family ((wide.1.trans (wide.2.1.trans u)).le) (next_lt h)
  refine ⟨f,fun n p => ?_⟩
  let s := extract p
  have e : s.seq.otp = Order.succ x := (mass_of p).symm.trans (f.atTicket p)
  have z := u.trans_eq e.symm
  have v := finish p ((f.atTicket p).le.trans (Order.succ_le_iff.mpr (hi.trans_lt gain)))
  refine ⟨s.unapproved (wide.2.1.trans z).le,⟨s,e,
    fun q => z.not_ge (R5KWideSeed.Joint.plays_iff.mp q),?_⟩,fun j l q => (v j l q).2⟩
  intro b g
  exact (Order.lt_succ x).not_ge (e.ge.trans ((iff_game.mp g).trans_eq b.symm))

theorem complete (u : κ ≤ count E) : Game E host ∧ κ < B ∧
    Placed E host (fun i => if h : inside host i then (fixed E).atRow ⟨i,h⟩ else E) := by
  letI := globalWO
  have l (i : Row host) : fits E i := (mass_low (accepted i)).le.trans u
  refine ⟨iff_game.mpr (height.le.trans u),(u.trans (R5KWideTransfer.upper E)).trans_lt
    (typein_lt_type _ _),fun i => ?_,fun i j r => ?_⟩
  · simp only [dif_pos (show inside host i.val from i.property)]; exact (fixed E).enter _ (l i)
  simp only [dif_pos (show inside host i.val from i.property),dif_pos (show inside host j.val from j.property)]
  exact (fixed E).next r (l j) (fun _ => absorbs (mass_low (accepted i)) u)

theorem alternative : (Game fourth host ∧ κ < B) ∨
    ∃ f : Family (Order.succ (count ready)), ∀ n, test (f.label n) →
      (∃ s : Piece (f.label n), ¬Game ready s.seq ∧ ¬R5KWideSeed.Joint.Plays s.seq) ∧
      ∀ j, f.label n < lastFamily.label j → test (lastFamily.label j) →
        Paired (f.label n) (lastFamily.label j) := by
  rcases le_or_gt κ (count ready) with h|h
  · have k := complete (E:=fourth) (h.trans (le_self_add.trans Wire.beyond))
    exact .inl ⟨k.1,k.2.1⟩
  obtain ⟨f,v⟩ := escape wide.2.2 le_rfl h
  refine .inr ⟨f,fun n p => ?_⟩
  obtain ⟨_,⟨s,_,q,r⟩,u⟩ := v n p
  exact ⟨⟨s,r rfl,q⟩,u⟩
end R5KHostForest
