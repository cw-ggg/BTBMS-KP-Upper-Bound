import R5KWideTransferSplit

/-! 允许实际挑战和阶段决定落点，无预定菜单。最小化后得到整个原域上的一步策略。 -/
set_option autoImplicit false
noncomputable section
namespace R5KWideTransfer
open BTBMS R5KFullRoute R5TRExtraComplete R5KWideSeed Ordinal OmegaY.PTO.Gap Thin
open R5KFairOrdinary (ρ B o M)
open R5KLowerGap (fourth)
open R5KGraphCeiling (Check check_iff)
variable {E G : BTBMS.Std} {Q : Declared.Order}

abbrev Nodes (E : BTBMS.Std) := {H : BTBMS.Std // Point H ∧ Step E H}
abbrev earlier (E : BTBMS.Std) := Subrel BTBMS.Std.lt (fun H => Point H ∧ Step E H)

def count (E : BTBMS.Std) := letI := globalWO; type (earlier E)

def Move (E : BTBMS.Std) (T : BTBMS.Std → Prop) :=
  ∀ L : Pack, ∃ k, ∀ t ≥ k, ∃ G, Seen E G L t ∧ T G

def Game (E : BTBMS.Std) (Q : Declared.Order) := ∃ R : Row Q → BTBMS.Std → Prop,
  (∀ x, Move E (R x)) ∧ ∀ x F, R x F → ∀ y, Prior Q y x → Move F (R y)

theorem Move.choose {T : BTBMS.Std → Prop} (m : Move E T) : ∃ G, T G := by
  obtain ⟨k,h⟩ := m (.ofJoint [])
  obtain ⟨G,_,a⟩ := h k le_rfl
  exact ⟨G,a⟩

theorem Move.min {T : BTBMS.Std → Prop} (m : Move E T) (h : ∀ F, T F → ¬BTBMS.Std.lt F G) :
    Step E G := by
  have s (L : Pack) : ∃ k, ∀ t ≥ k, Seen E G L t := by
    obtain ⟨k,w⟩ := m L
    refine ⟨k,fun t l => ?_⟩
    obtain ⟨H,⟨a,F,p,q,d⟩,v⟩ := w t l
    exact ⟨a,F,p,(not_lt.mp (h H v)).trans q,d⟩
  obtain ⟨k,r⟩ := s (.ofJoint [])
  obtain ⟨_,_,u,v,_⟩ := r k le_rfl
  exact ⟨v.trans_lt u,s⟩

theorem place (h : Game E Q) : Nonempty (Prior Q ↪r earlier E) := by
  letI := globalWO
  letI := Q.wo
  obtain ⟨R,a,b⟩ := h
  choose f k least using fun x => globalWO.wf.has_min {F | R x F} (a x).choose
  let g (x : Row Q) : Nodes E :=
    ⟨(cut (f x)).here,(cut (f x)).point,((a x).min (least x)).lower (cut (f x)).le⟩
  refine ⟨RelEmbedding.ofMonotone g ?_⟩
  intro x y l
  exact (cut (f x)).le.trans_lt (((cut (f y)).iff_lt _).mp
    ((b y _ (k y) x l).min (least x)))

theorem Step.move (h : Step E G) : Move E (fun F => G = F) := by
  intro L
  obtain ⟨k,u⟩ := h.2 L
  exact ⟨k,fun t l => ⟨G,u t l,rfl⟩⟩

theorem iff_game : Game E Q ↔ Q.otp ≤ count E := by
  letI := globalWO
  letI := Q.wo
  refine ⟨fun h => (place h).some.ordinal_type_le,fun l => ?_⟩
  obtain ⟨f⟩ := type_le_iff'.mp (show type (Prior Q) ≤ type (earlier E) from l)
  refine ⟨fun x F => (f x).val = F,fun x => (f x).property.2.move,?_⟩
  rintro x F rfl y p
  exact ((f x).property.1 _ (f.map_rel_iff.mpr p)).move

theorem all : (∀ Q, SourceTree Q → Game E Q) ↔ κ ≤ count E := by
  exact ⟨fun h => Bare.pto_le fun Q p => iff_game.mp (h Q (source p)),
    fun h _ t => iff_game.mpr ((Bare.otp_le t.1).trans h)⟩

theorem upper (E : BTBMS.Std) : count E ≤ ρ E := by
  letI := globalWO
  let f (x : Nodes E) : Below E := ⟨x.val,x.property.2.1⟩
  let g : earlier E ↪r prior E := RelEmbedding.ofMonotone f (fun _ _ h => h)
  exact g.ordinal_type_le.trans_eq (type_subrel _ _)

theorem strict (m : ℕ) (hm : 4 ≤ m) (h : ∀ Q, SourceTree Q → Game (R5KFairOrdinary.seed m) Q) :
    κ < B := by
  letI := globalWO
  refine R5KFairOrdinary.strict_iff.mpr ⟨m,hm,fun Q g => ?_⟩
  letI := Q.wo
  exact check_iff.mpr (((iff_game.mp (h Q g)).trans (upper _)).trans_eq
    (type_subrel BTBMS.Std.lt _).symm)

theorem growth (s : Step E G) : count G < count E := by
  letI := globalWO
  let g : Nodes E := ⟨(cut G).here,(cut G).point,s.lower (cut G).le⟩
  let f (x : Nodes G) : {z : Nodes E // earlier E z g} :=
    ⟨⟨x.val,x.property.1,s.lower x.property.2.1.le⟩,((cut G).iff_lt _).mp x.property.2⟩
  let h : earlier G ↪r Subrel (earlier E) (fun z => earlier E z g) :=
    RelEmbedding.ofMonotone f (fun _ _ u => u)
  exact (h.ordinal_type_le.trans_eq (type_subrel _ _)).trans_lt (typein_lt_type _ _)

theorem beyond : M * omega0 < count fourth := by
  letI := globalWO
  letI := o
  let f (i : Joint.Cell) : Nodes R5KWideSeed.top := ⟨(cut (stack i).val).here,
    (cut _).point,(native (E:=R5KWideSeed.top) i (Joint.start _)).lower (cut _).le⟩
  have inc (i j) (l : order i j) : earlier R5KWideSeed.top (f i) (f j) :=
    (cut (stack i).val).le.trans_lt (((cut (stack j).val).iff_lt _).mp (native i (Joint.can l)))
  exact (Joint.size.ge.trans (RelEmbedding.ofMonotone f inc).ordinal_type_le).trans_lt (growth entry)

theorem witness (h : M < κ) : ∃ Q, SourceTree Q ∧ Q.otp = Order.succ (M * omega0) ∧
    Game fourth Q ∧ ¬Joint.Plays Q ∧ (∀ P, Slice Q P → Joint.Plays P) ∧
    (∀ n, ¬Erase Q n) ∧ ∃ P, Slice Q P ∧ Critical o P ∧ Game fourth P := by
  obtain ⟨Q,t,e,b,u⟩ := Joint.obstruction h
  have l := margin.trans ((Order.lt_succ _).trans_eq e.symm)
  obtain ⟨P,s,r⟩ := slice t.1 l
  exact ⟨Q,t,e,iff_game.mpr (e.le.trans (Order.succ_le_iff.mpr beyond)),b,u,
    fun n a => l.not_ge ((finite_iff o t.1).mp ⟨n,a⟩).le,
    P,s,critical s.2.1 r,iff_game.mpr (r.le.trans (margin.trans beyond).le)⟩

theorem blocker (h : count E < κ) : ∃ Q, SourceTree Q ∧ Q.otp = Order.succ (count E) ∧
    ¬Game E Q ∧ (∀ P, Slice Q P → Game E P) := by
  have v := (Order.succ_le_iff.mpr (OneY.PairPTO.epsilonAbove_lt _)).trans_lt (R5KClosure.jump h)
  obtain ⟨Q,t,e⟩ := R5KFairOrdinary.source_iff.mpr v
  exact ⟨Q,t,e,fun g => (Order.lt_succ _).not_ge (e.ge.trans (iff_game.mp g)),
    fun P s => iff_game.mpr (Order.lt_succ_iff.mp ((slice_lt s).trans_eq e))⟩

#print axioms iff_game
#print axioms strict
#print axioms beyond
#print axioms witness
#print axioms blocker
end R5KWideTransfer
