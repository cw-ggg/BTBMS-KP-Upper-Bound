import R5TRJoinedActual
import R5TRSiblingProxy
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRSiblingBound
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRAssembly.Request (allSlots)
open R5WCode Encodable Denumerable
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {facts : Facts M} {a : Start f facts} {r : Span a} {q tok d e : M.R} {s b u j : M.N}
  {X : Type} {Γ : Ctx M X} {x y z p α β : M.R} {k l i : M.N}
open R5TRTerminal (Body selected)
open R5TRHigher.Join (high rhs)
open R5TRSibling (rowDefined)
open OmegaY.PTO.Gap.SetTree (Term)
section General
omit [LinearOrder M.N] [Zero M.N]
variable {A B : Axis M}

theorem byIndex (d : A.Defined) (tr : R5TRReadback.Transitive A)
    (irr : ∀ x, A.has x → ¬A.lt x x) (h : Stream G A.has A.lt q) (i j : M.N) :
    A.lt (G.col q i) (G.col q j) ↔ M.pred lessIndex j i := by
  have down (v : M.N) : ∀ u, M.pred lessIndex v u → A.lt (G.col q u) (G.col q v) := by
    have low : Simple (numCtx M) (fun n => M.pred lessIndex v n → A.lt (G.col q n) (G.col q v)) := by
      have n := num (numId M)
      exact ((Local.Num.const v).lt n).imp ((G.col_def (Real.const q) n).binary (Real.const _) d.lt)
    refine G.induction low (fun l => (G.ar.zero _ l).elim) ?_
    intro n prev lt
    rcases Words.beforeNext G lt with l|rfl
    · exact tr _ _ _ (h.1 _) (h.1 _) (h.1 _) (h.2 _) (prev l)
    exact h.2 _
  refine ⟨fun l => ?_,down j i⟩
  rcases Words.triN G j i with t|rfl|t
  · exact t
  · exact (irr _ (h.1 _) l).elim
  exact (irr _ (h.1 _) (tr _ _ _ (h.1 _) (h.1 _) (h.1 _) l (down i j t))).elim

theorem one (hx : A.has x) : ∃ w, (words G A).has w ∧ G.col w G.zero = embed G x := by
  obtain ⟨w,h,t⟩ := R5TRReadback.cons G (embed G x) (R5TRCursor.blank G)
  simp only [R5TRCursor.blankAt] at t
  have mem (i) : (R5TRCursor.alphabet G A).has (G.col w i) := by
    rcases G.ar.pred i with rfl|⟨i,rfl⟩
    · rw [h]; exact rhs _ hx
    rw [t]; exact .inl ⟨_,rfl,rfl⟩
  refine ⟨w,⟨mem,?_,_,t G.zero⟩,h⟩
  intro i j lt
  rcases G.ar.pred j with rfl|⟨j,rfl⟩
  · exact (G.ar.zero _ lt).elim
  rw [t]; exact R5TRCursor.least G A _ (mem i)

/-- The first letter determines strictness. One-letter words witness totality. -/
theorem viaStream (d : A.Defined) (tr : R5TRReadback.Transitive A)
    (irr : ∀ x, A.has x → ¬ A.lt x x) (h : Stream G A.has A.lt q)
    (s : Stream G B.has B.lt z)
    (down : ∀ i j, M.pred lessIndex j i → B.lt (G.col z i) (G.col z j)) :
    Nonempty (Body G (selected G A q) B) := by
  let S := selected G A q
  have sd : S.Defined := ⟨fun t => (d.has t).and (exN fun _ p _ u =>
    (G.col_def (Real.const q) (num u)).eq (real (p.real t))),d.lt⟩
  have order := byIndex d tr irr h
  have lin : Linear M S.has S.lt := by
    refine ⟨fun x a => irr x a.1,fun _ _ _ a b c => tr _ _ _ a.1 b.1 c.1,?_⟩
    rintro _ _ ⟨_,i,rfl⟩ ⟨_,j,rfl⟩
    rcases Words.triN G j i with l|rfl|l
    · exact .inl ((order _ _).mpr l)
    · exact .inr (.inl rfl)
    exact .inr (.inr ((order _ _).mpr l))
  obtain ⟨parts,part⟩ := binary_family G (E:=fun x _ => x = G.numeral G.zero)
    (fun t _ => Simple.eqR t (Term.const _))
  obtain ⟨F,g⟩ := binary_family G (E:=fun x y => ∃ i, G.col q i = x ∧ G.col z i = y)
    (fun t u => exN fun _ k _ i => ((G.col_def (Real.const q) (num i)).eq (real (k.real t))).and
      ((G.col_def (Real.const z) (num i)).eq (real (k.real u))))
  obtain ⟨K,k⟩ := binary_family G (E:=fun x w => G.col w G.zero = embed G x)
    (fun t u => (G.col_def (real u) (Local.Num.const _)).eq ((Real.const _).pair G (real t)))
  refine ⟨?_⟩
  refine ⟨⟨S,sd,lin,point G,pointPaid G,parts,fun _ _ => ⟨_,rfl,(part _ _).mpr rfl⟩,
    fun _ _ _ _ a b _ _ _ _ _ => .inr (a.trans b.symm),?_⟩,K,?_,?_⟩
  · intro _ _
    refine .inl ⟨F,?_,?_⟩
    · rintro _ ⟨⟨_,i,rfl⟩,_⟩; exact ⟨_,s.1 i,(g _ _).mpr ⟨i,rfl,rfl⟩⟩
    intro _ _ _ _ _ _ l _ _ a b
    obtain ⟨i,rfl,rfl⟩ := (g _ _).mp a
    obtain ⟨j,rfl,rfl⟩ := (g _ _).mp b
    exact down _ _ ((order i j).mp l)
  · intro x hx
    obtain ⟨w,hw,e⟩ := one (G:=G) (A:=S) hx
    exact ⟨w,hw,(k _ _).mpr e⟩
  intro _ _ _ _ hx hy l _ _ a b
  refine ⟨G.zero,fun _ p => (G.ar.zero _ p).elim,?_⟩
  rw [(k _ _).mp a,(k _ _).mp b]
  exact high (H:=S) _ hx hy l
end General

local notation "B" => Pools.row (R5TRSibling.pool a) q
local notation "O" => Pools.row (Request.pool a) q

theorem motherIrr (actual : R5TRJoined.Actual a) (hx : r.mothers.has x) : ¬r.mothers.lt x x := by
  obtain ⟨w,sp,_⟩ := R5TRLater.total hx
  intro l
  obtain ⟨i,_,lt⟩ := (R5TRLater.compare actual.tail hx hx sp sp).mp l
  obtain ⟨_,_,_,_,h⟩ := sp
  rw [h] at lt
  exact a.D.alphabetPaid.order.irrefl _ (a.D.letterMem ..) lt

theorem motherTrans (r : Span a) : R5TRReadback.Transitive r.mothers :=
  fun _ _ _ _ _ _ => r.p.trans a r.top _ _ _

/-- Reconstruct the original first branch with an actual internal old stream. -/
theorem bodies_iff (actual : R5TRJoined.Actual a) (v : Chosen G a.P r.mothers q) :
    R5TRJoined.Bodies r q ↔ (Request.pool a).bad q := by
  refine ⟨R5TRJoined.readback actual v,?_⟩
  rintro ⟨z,h⟩
  obtain ⟨tok,t,_⟩ := r.token v
  have mixed : Stream G (B).has (B).lt z := ⟨fun i => (R5TRSibling.member t).mpr (.inl (h.1 i)),
    fun i => (R5TRSibling.oldCompare actual.tail t (h.1 _) (h.1 _)).mpr (h.2 i)⟩
  have strict (i j) (l : M.pred lessIndex j i) : (O).lt (G.col z i) (G.col z j) := by
    rw [R.less] at l
    exact (R5TRSibling.oldCompare actual.tail t (h.1 _) (h.1 _)).mp (R5TRSibling.descent mixed l)
  exact .inl fun _ sp _ => (R5TRJoined.rebuild_iff actual.tail v sp).mpr
    (viaStream (rowDefined r) (motherTrans r) (fun _ => motherIrr actual) v.1 h strict)
end
end R5TRSiblingBound
