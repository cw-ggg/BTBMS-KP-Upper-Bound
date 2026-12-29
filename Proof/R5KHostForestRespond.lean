import R5KHostForestClock
import R5KWideTransfer

/-! 地址仅依赖原行及起始森林。首次应答与真降均有晚阶段物理路径和真账展示。 -/
set_option autoImplicit false
noncomputable section
namespace R5KHostForest
open OneY.PairPTO OneY.PairPTO.ACA Calibration OmegaY.PTO.Gap
open Ordinal R5KFullRoute R5KUniformSource R5KFairOrdinary
open R5KWideTransfer (Game count earlier Nodes Point Step Delivery Pack deliver)
open R5TRExtraComplete (globalWO)
open scoped Classical Ordinal

variable {E : BTBMS.Std} {a : ℕ} {Q : Declared.Order} {d : O}

def selected (d : O) (a : ℕ) := test a ∧ repeatable d a

theorem actualBranch (d : O) (v : test a) : ∃ Q, SourceTree Q ∧ Q.rel = host.rel ∧
    ∀ i, inside Q i ↔ inside host i ∧ (key i < a ∧ repeatable d (key i) ∨ key i = a) := by
  let p := stage (P:=selected d) (fun i h => valid i h.1) a
  let s := extract v
  have h : R5KSeedSource.Split p.Q s.seq a := ⟨p.code,s.same,
    fun i k => ((p.exact_rows _).mp k).2,fun i k => ((s.rows _).mp k).ge⟩
  obtain ⟨Z,r,t,_,g⟩ := h.combine p.proof.1 s.tree.1
  refine ⟨Z,t,r,fun i => ?_⟩
  rw [g,p.exact_rows,s.rows,link.agree]
  change ((test (key i) ∧ repeatable d (key i)) ∧ key i < a ∨ key i = a) ↔ _
  exact ⟨fun u => u.elim (fun j => ⟨j.1.1,.inl ⟨j.2,j.1.2⟩⟩)
    (fun j => ⟨show test (key i) from j.symm ▸ v,.inr j⟩),
    fun u => u.2.imp_left fun j => ⟨⟨u.1,j.2⟩,j.1⟩⟩

abbrev fits (E : BTBMS.Std) (i : Row host) := massAt (tag i) ≤ count E

structure Map (E : BTBMS.Std) where
  atRow : Row host → BTBMS.Std
  enter : ∀ i, fits E i → Step E (atRow i)
  next : ∀ {i j}, Prior host i j → fits E j →
    (tag i < tag j → repeatable (count E) (tag i)) → Step (atRow j) (atRow i)

theorem mapping (E : BTBMS.Std) : Nonempty (Map E) := by
  letI := globalWO
  have get (i : Row host) (h : fits E i) : ∃ v : Nodes E,
      typein (R5KWideTransfer.earlier E) v = slot (count E) i :=
    typein_surj _ (slot_bound i h)
  let f (i : Row host) := if h : fits E i then (get i h).choose.val else E
  refine ⟨f,fun i h => ?_,?_⟩
  · rw [show f i = _ from dif_pos h]
    exact (get i h).choose.property.2
  intro i j r t c
  have u : fits E i := by
    have m : tag i ≤ tag j := R5KSeedSource.asc RawModel.standardModel _ _ r
    rcases m.lt_or_eq with l|e
    · exact le_self_add.trans_eq (c l)
    unfold fits
    rw [e]; exact t
  rw [show f i = _ from dif_pos u,show f j = _ from dif_pos t]
  exact (get j t).choose.property.1 _ ((typein_lt_typein (R5KWideTransfer.earlier E)).mp
    ((get i u).choose_spec.trans_lt ((slot_inc r c).trans_eq (get j t).choose_spec.symm)))

def fixed (E : BTBMS.Std) := Classical.choice (mapping E)

theorem Map.effect (m : Map E) (v : massAt a ≤ count E) {i j : Row host}
    (p : branch (count E) a i) (q : branch (count E) a j) (r : Prior host i j) :
    Step E (m.atRow j) ∧ Step (m.atRow j) (m.atRow i) ∧
    ∀ L : Pack, ∃ k, ∀ t ≥ k, Delivery (m.atRow j) (m.atRow i) L t := by
  have h := m.next r (fit v q) (fun l => (p.resolve_right
    (l.trans_le (q.elim (fun t => t.1.le) Eq.le)).ne).2)
  exact ⟨m.enter _ (fit v q),h,deliver h⟩

theorem Map.response (m : Map E) (v : massAt a ≤ count E) (same : Q.rel = host.rel)
    (b : ∀ i, inside Q i → ∃ z : Row host, z.val = i ∧ branch (count E) a z) : Game E Q := by
  choose z k using fun i : Row Q => b _ i.property
  refine ⟨fun i F => m.atRow (z i) = F,fun i => (m.enter _ (fit v (k i).2)).move,?_⟩
  rintro i F rfl j r
  have l : Prior host (z j) (z i) := by
    change standard host.rel (z j).val (z i).val
    rw [(k j).1,(k i).1,← same]
    exact r
  exact (m.effect v (k j).2 (k i).2 l).2.1.move

theorem covered (v : test a) (l : massAt a ≤ count E) :
    ∃ Q, SourceTree Q ∧ Q.rel = host.rel ∧ Game E Q ∧
      ∀ i, inside Q i ↔ inside host i ∧
        (key i < a ∧ repeatable (count E) (key i) ∨ key i = a) := by
  obtain ⟨Q,t,r,b⟩ := actualBranch (count E) v
  exact ⟨Q,t,r,(fixed E).response l r (fun i j => ⟨⟨i,((b i).mp j).1⟩,rfl,((b i).mp j).2⟩),b⟩

end R5KHostForest
