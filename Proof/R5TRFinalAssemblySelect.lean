import R5TRFinalAssemblyBase
import R5TRClosedSelect
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
namespace R5TRFinalAssembly
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRNeighbors R5TRJoined R5TRHigher
open R5TRCursor (program)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {q tok : M.R} {n : ℕ} {S : M.F}
  {s : Stage G} {u : Program.State a s}
open R5TRClosedSelect (Seeded restrict restrictAt initial)

/-- 逐坐标核对同一呈示能否原样用于筛选域。 -/
theorem restrict_iff : a.Offers n (restrict a S) q ↔
    a.Offers n S q ∧ ∀ i, Seeded a (Rows.mother G (G.col q i)) := by
  refine ⟨R5TRClosedSelect.ofOffers,?_⟩
  rintro ⟨off,seed⟩
  refine ⟨?_,off.2⟩
  intro i
  obtain ⟨p,j,x,h,e⟩ := off.1 i
  have g := seed i
  rw [e,(Rows.fields _ _ _).2] at g
  exact ⟨p,j,x,⟨(restrictAt a S p).mpr ⟨h.1,g⟩,h.2⟩,e⟩

theorem ofSeeded (seed : ∀ i, Seeded a (Rows.mother G (G.col q i))) : SelectedRoot a q :=
  fun _ _ _ => R5TRClosedSelect.selected seed

theorem ofRestriction (keep : ∀ i, i < m-1 → ∀ s (u : Program.State a s), (program a).Trace i s u →
    ∀ q, a.Offers i (a.mothersOf s) q → a.Offers i (restrict a (a.mothersOf s)) q) : Ordinary a :=
  fun i hi s u tr q off => ofSeeded (restrict_iff.mp (keep i hi s u tr q off)).2

theorem ofMothers (seed : ∀ p, M.upper p a.U → Seeded a p) : Ordinary a :=
  fun _ _ _ u _ _ off => ofSeeded (fun i => seed _ (a.family (u.r.sub u.projects) off i))

local notation "free₀" => free G (G.numeral G.zero)

/-- 每个原母号在原自由首池所选列上都有一个真实前缀。
该母号满足 Seeded 当且仅当这个前缀也在筛选域中。 -/
theorem originOfMother {p v : M.R} (orig : Chosen G a.P (row a free₀) v)
    (mem : M.upper p a.U) : ∃ j s L D A E B,
    Log f s L D A ∧ p = mother G s (R.M.atIndex D L) (data G L D A) ∧ 0 < L ∧
    Prefix R G (R.M.S 0) D E A B ∧
    G.col (G.col v j) G.zero = mother G s (R.M.atIndex D (R.M.S 0)) (data G (R.M.S 0) E B) ∧
    (Seeded a p ↔ (initial a).has (G.col v j)) := by
  obtain ⟨k,lastMark⟩ := (mothersAt a.W a.H _).mp mem
  have sel := (selectedBefore a.chart (endHere G) lastMark).2 _ (here G G.zero false)
    (prior G G.zero false)
  obtain ⟨tag,ht,w⟩ := a.written _ mem
  obtain ⟨s,L,D,A,log,e⟩ := chartRegistered a.writes ht w
  have mom := (R5TRBooks.sides G p (G.numeral k)).1.trans e
  rw [e] at w
  obtain ⟨pos,first⟩ := R5TRClosedSelect.freeLink (a:=a) ⟨tag,ht,w⟩
  have bad : Bad G (row a (G.col A 0)) := by rw [first]; exact ⟨v,orig.1⟩
  obtain ⟨E,B,x,pre,er,hr,pick⟩ := R5TROldColumn.selectedPrefix facts a.writes a.chart sel mom pos bad
  rw [first] at hr pick
  obtain ⟨_,v',ch,j,rfl⟩ := (R5TRBooks.read a.chart (here G _ _) hr x).mp pick
  have uniq := chooseBad G _ _ a.price.paid (poolDefined a.w a.H a.cmp free₀)
    (fun _ r => a.price.support _ r.1.1) ⟨v,orig.1⟩
  obtain rfl := uniq.unique ch orig
  refine ⟨j,s,L,D,A,E,B,log,e,pos,pre,er,?_,?_⟩
  · rintro ⟨_,_,_,_,_,em,i,hit⟩
    obtain ⟨rfl,_,d⟩ := motherInj (e.symm.trans em)
    obtain ⟨rfl,rfl,rfl⟩ := dataInj d
    refine ⟨by rw [R5TRClosedSelect.rowEq]; exact orig.1.1 j,_,_,_,_,
      log.prefix ((R.M.next _ _).mpr pos) pre,?_,i,?_⟩
    · rw [pre.1 _ le_rfl]; exact er
    rw [pre.1 0 (R.M.zero _)]; exact hit
  rintro ⟨_,_,_,_,_,_,em,i,hit⟩
  obtain ⟨rfl,_,d⟩ := motherInj (er.symm.trans em)
  obtain ⟨rfl,rfl,rfl⟩ := dataInj d
  refine ⟨_,_,_,_,log,e,i,?_⟩
  rw [←pre.1 0 (R.M.zero _)]; exact hit

/-- 另一个充分条件只涉及原自由首池的所选列。无需更换母集。 -/
theorem ofInitial {v : M.R}
    (orig : Chosen G a.P (row a (free G (G.numeral G.zero))) v)
    (stay : ∀ j, (initial a).has (G.col v j)) : Ordinary a := by
  apply ofMothers
  intro p mem
  obtain ⟨j,_,_,_,_,_,_,_,_,_,_,_,iff⟩ := originOfMother orig mem
  exact iff.mpr (stay j)

open R5TRClosedSelect (rowChosen choice)
theorem ofAgreement (f : Frame path R) (facts : Facts M) (w : HasW G) (sch : RealClock.Scheme G)
    (same : (rowChosen f facts w sch).choose = (choice f facts w sch).choose) :
    Ordinary (Start.actual f facts w sch) := by
  have orig := (rowChosen f facts w sch).choose_spec.1
  have seed := (choice f facts w sch).choose_spec.1
  exact ofInitial orig ((R5TRClosedSelect.agree orig seed).mp same)

/-- 交域版本。新登记仅供证明同址根出现，旧名费用仍来自原登记。 -/
theorem ofReselection {H : M.F} (chart : R5TRClosedSelect.Reselect a H)
    (keep : ∀ i, i < m-1 → ∀ s (u : Program.State a s), (program a).Trace i s u →
      ∀ q, a.Offers i (a.mothersOf s) q →
      ∀ j, M.upper (Rows.mother G (G.col q j)) (mothers a.W H)) : Ordinary a :=
  fun i hi s u tr q off => ofSeeded (fun j => R5TRClosedSelect.seedMothers chart (keep i hi s u tr q off j))
end
end R5TRFinalAssembly
