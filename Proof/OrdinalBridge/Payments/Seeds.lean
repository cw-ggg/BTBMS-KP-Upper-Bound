import OrdinalBridge.Payments.Exit

/-! Every interval before an exit has a common physical source. The ordinal
still to be paid, for each seed individually, is exactly the supremum of the
exit depths at the original zero names. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair.Incoming
open OmegaY YNext.TreeBook Ordinal
open IBLP.Shift (R)
open scoped Ordinal
open Relation (ReflTransGen)
noncomputable section
variable {K k r i M : ℕ} {p : Play K r} {F G : Frame} {X : IBLP.Diagram} {a b t : Point p}

theorem widths (d : ReflTransGen (Down K) G F) : F.width ≤ G.width := by
  induction d with
  | refl => exact le_rfl
  | tail _ e ih => exact (down_drop e le_rfl).1.trans ih

theorem reach (d : ReflTransGen (Down K) G F) (l : G.width≤M) (s : State K M F X) :
    ∃ Y, IBLP.Path X Y ∧ R Y ≤ R X ∧ State K M G Y := by
  induction d generalizing X with
  | refl => exact ⟨_,.here _,le_rfl,s⟩
  | tail d e ih =>
    obtain ⟨Y,q,h,f⟩ := advance s e ((widths d).trans l)
    obtain ⟨Z,v,w,t⟩ := ih f
    exact ⟨Z,q.trans v,w.trans h.le,t⟩

theorem point_source (a : Point p) (l : a.table.width≤M) :
    ∃ X, IBLP.Path (IBLP.Shift.F (index K M)) X ∧ R X<R (IBLP.Shift.F (index K M)) ∧
      State K M a.table X := by
  obtain ⟨X,q,h,f,_⟩ := bounded_initial K M r ((widths a.reached).trans l)
  obtain ⟨Y,v,w,t⟩ := reach a.reached l f
  exact ⟨Y,q.trans v,w.trans_lt h,t⟩

/-- A paid step includes both the original order edge and the actual transcript
of horizontal pushes, vertical splices, repairs, and the final reset. -/
def Paid (M : ℕ) (b a : Point p × IBLP.Diagram) :=
  Small M b.1 a.1 ∧ State K M a.1.table a.2 ∧ State K M b.1.table b.2 ∧
    ∃ z w, Payment K (funds K M b.1.table) (2*M) a.1.table a.2 z b.1.table b.2 w

theorem paid_step (e : Small M b a) (s : State K M a.table X) :
    ∃ Y, Paid M (b,Y) (a,X) ∧ State K M b.table Y := by
  obtain ⟨z,g,f⟩ := s
  obtain ⟨Y,w,h,o,_,t⟩ := down e.1.2 e.2 (g.weaken (funds_le e.1.2 e.2)) f
  exact ⟨Y,⟨e,⟨_,g,f⟩,⟨w,o,t⟩,z,w,h⟩,w,o,t⟩

theorem paid_prefix (h : ReflTransGen (Small M) t a) (s : State K M a.table X) :
    ∃ Y, ReflTransGen (Paid M) (t,Y) (a,X) ∧ State K M t.table Y := by
  induction h generalizing X with
  | refl => exact ⟨_,.refl,s⟩
  | tail _ e ih =>
    obtain ⟨Y,q,f⟩ := paid_step e s
    obtain ⟨Z,v,w⟩ := ih f
    exact ⟨Z,.tail v q,w⟩

theorem paid_exit (q : Frame → ℕ) (a : Point p) (h : a.table.width ≤ q a.table) :
    ∃ X, IBLP.Path (IBLP.Shift.F (index K (q a.table))) X ∧
      R X<R (IBLP.Shift.F (index K (q a.table))) ∧ State K (q a.table) a.table X ∧
      ∀ b, Exit q b a ↔ ∃ t Y, ReflTransGen (Paid (q a.table)) (t,Y) (a,X) ∧
        Fire b t ∧ q a.table < b.table.width := by
  obtain ⟨X,l,u,s⟩ := point_source a h
  refine ⟨X,l,u,s,?_⟩
  intro b
  constructor
  · rintro ⟨t,r,e,w⟩
    obtain ⟨Y,k,_⟩ := paid_prefix r s
    exact ⟨t,Y,k,e,w⟩
  rintro ⟨t,Y,d,e,w⟩
  refine ⟨t,?_,e,w⟩
  exact d.lift Prod.fst (fun _ _ h => h.1)

theorem cofinal_exit (q : Frame → ℕ) (a : Point p) {β : Ordinal.{0}} (l : β<depth q a) :
    ∃ b, Exit q b a ∧ β≤depth q b := by
  rw [depth,Acc.rank_eq,Ordinal.lt_iSup_iff] at l
  obtain ⟨b,h⟩ := l
  exact ⟨b.val,b.property,Order.lt_succ_iff.mp h⟩

def bandGame (k r : ℕ) := (play (k+1) r (Nat.succ_pos _)).some

theorem exists_zero (p : Play K r) : ∃ a : Point p, a.name=0 := by
  have h : PTO.Fair.Lt K r 0 1 := ((PTO.Fair.address K r).last 0).resolve_left (by decide)
  obtain ⟨a,w,_⟩ := point_step (⟨0,1,_,p.root,.refl⟩ : Point p) h
  exact ⟨a,w⟩

def zero (k r : ℕ) : Point (bandGame k r) := (exists_zero (bandGame k r)).choose

theorem zero_depth (q : Frame → ℕ) (k r : ℕ) : depth q (zero k r) = PTO.Fair.gamma (k+1) r := by
  have v : value (zero k r)=PTO.Fair.gamma (k+1) r := by
    rw [value,show (zero k r).name=0 from (exists_zero (bandGame k r)).choose_spec];rfl
  exact (fixed_depth q _ (by rw [v];exact PTO.Fair.gamma_fixed k r)).trans v

/-- Each seed can be tested separately. The threshold may depend on the key
length, the band count, and the whole frame reached at the previous exit. -/
theorem seed_exits (q : ℕ → Frame → ℕ) (k : ℕ) :
    PTO.b (k+2) = ⨆ r, depth (q r) (zero k r) := by
  simp_rw [zero_depth]
  apply le_antisymm
  · apply (PTO.fixed_fair_lub (k+1)).2
    rintro _ ⟨r,rfl⟩
    exact (PTO.Fair.gamma_gap _ _).le.trans (Ordinal.le_iSup _ (r+1))
  exact Ordinal.iSup_le_iff.mpr fun r =>
    (typein_lt_type _ _).le.trans (PTO.fixed_fair_lt (k+1) r).le

theorem seed_le_iff (q : ℕ → Frame → ℕ) (k : ℕ) (α : Ordinal.{0}) :
    PTO.b (k+2) ≤ α ↔ ∀ r, depth (q r) (zero k r) ≤ α := by
  rw [seed_exits q,Ordinal.iSup_le_iff]

theorem third_le_iff (q : ℕ → Frame → ℕ) (m : ℕ) :
    PTO.b 3 ≤ R (IBLP.Shift.F m) ↔ ∀ r, depth (q r) (zero 1 r) ≤ R (IBLP.Shift.F m) :=
  seed_le_iff q 1 _

/-- No finite bound can suffice even for one fixed choice of r. The depths of
individual crossing targets above any prescribed width are cofinal in gamma. -/
theorem arbitrary_width (k r M : ℕ) {β : Ordinal.{0}} (l : β < PTO.Fair.gamma (k+1) r) :
    ∃ b, Exit (fun _ => M) b (zero k r) ∧ M < b.table.width ∧ β ≤ depth (fun _ => M) b := by
  obtain ⟨b,e,v⟩ := cofinal_exit (fun _ => M) (zero k r) (l.trans_eq (zero_depth _ _ _).symm)
  exact ⟨b,e,by obtain ⟨_,_,_,w⟩ := e; exact w,v⟩

#print axioms point_source
#print axioms paid_exit
#print axioms cofinal_exit
#print axioms zero_depth
#print axioms seed_exits
#print axioms third_le_iff
#print axioms arbitrary_width
end
end WeakRelay.LinkFair.Incoming
