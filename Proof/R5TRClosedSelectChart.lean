import R5TRClosedSelectPrefix
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedSelect
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRFibres R5TRNeighbors R5TRAssembly
open R5TRJoined (root rootAt rate closed chosen below_iff Bounds)
open R5TRClosed (record)
open R5TRPropagate (event Register)
open R5TRBooks (domainAt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {q x y u p b : M.R} {s L D t : M.N} {A : M.R}
open R5TRBooks (BeforeCut Row Rule cells mothers names absent)
local notation "free₀" => free G (G.numeral G.zero)
local notation "start₀" => event G G.zero false
variable {H : M.F} {tag : M.R}

/-- Retain entire original edges, including the original name and frozen log. -/
def writes (a : Start f facts) := (binary_family G
  (E:=fun t p => G.edge a.F t p ∧ Seeded a p)
  (fun t p => (G.edge_def (Term.const _) t p).and (seededLow a p))).choose

theorem writesAt (a : Start f facts) (t p : M.R) :
    G.edge (writes a) t p ↔ G.edge a.F t p ∧ Seeded a p :=
  (binary_family G (E:=fun t p => G.edge a.F t p ∧ Seeded a p)
    (fun t p => (G.edge_def (Term.const _) t p).and (seededLow a p))).choose_spec _ _

theorem backGrow (prev : M.upper p (table f)) (g : Grow f tag p y) (h : Seeded a y) : Seeded a p := by
  obtain ⟨s,L,U,A,E,B,rfl,rfl,pre,_⟩ := g
  obtain ⟨_,_,_,_,_,e,i,v⟩ := h
  obtain ⟨rfl,_,d⟩ := motherInj e
  obtain ⟨rfl,rfl,rfl⟩ := dataInj d
  exact ⟨_,_,_,_,unpack f prev,rfl,i,by rw [pre.1 _ (R.M.zero _)]; exact v⟩

/-- The only modified recursion clause is the free base case. -/
theorem recursion (ht : (axis a.W).has tag) :
    G.edge (writes a) tag y ↔ ∃ p, M.upper p (table f) ∧ Grow f tag p y ∧
      ((Root G p ∧ Seeded a p ∧ ∃ tok, tag = free G tok) ∨
        ∃ β, G.edge (writes a) β p ∧ (axis a.W).has β ∧ (axis a.W).lt β tag) := by
  rw [writesAt,chartAt a.writes ht]
  constructor
  · rintro ⟨⟨p,m,g,k⟩,h⟩
    have z := backGrow m g h
    refine ⟨p,m,g,?_⟩
    rcases k with ⟨r,t⟩|⟨β,e,l⟩
    · exact .inl ⟨r,z,t⟩
    exact .inr ⟨β,(writesAt a _ _).mpr ⟨e,z⟩,l⟩
  rintro ⟨p,m,g,⟨r,h,t⟩|⟨β,e,l⟩⟩
  · exact ⟨⟨p,m,g,.inl ⟨r,t⟩⟩,along h g⟩
  obtain ⟨k,h⟩ := (writesAt a _ _).mp e
  exact ⟨⟨p,m,g,.inr ⟨β,k,l⟩⟩,along h g⟩

theorem writeIff : Written G (axis a.W) (writes a) p ↔ Written G (axis a.W) a.F p ∧ Seeded a p := by
  simp only [Written,writesAt]
  exact ⟨fun ⟨t,h,e,z⟩ => ⟨⟨t,h,e⟩,z⟩,fun ⟨⟨t,h,e⟩,z⟩ => ⟨t,h,e,z⟩⟩

theorem domainIff (a : Start f facts) (x : M.R) :
    M.upper x (R5TRBooks.domain a.W (writes a) f) ↔
      M.upper x (R5TRBooks.domain a.W a.F f) ∧ Seeded a (G.col x G.zero) := by
  rw [domainAt,domainAt,writeIff,and_assoc]

theorem rowAt (a : Start f facts) (H : M.F) :
    Row a.W (writes a) f a.cmp H start₀ free₀ = initial a := by
  unfold initial
  rw [rowEq]
  refine axisEq ?_ (fun _ _ => Iff.rfl)
  intro x
  change BeforeCut _ _ _ _ _ _ ∧ _ ↔ (BeforeCut _ _ _ _ _ _ ∧ _) ∧ _
  rw [R5TRBooks.firstBefore a.w,R5TRBooks.firstBefore a.w,domainIff]
  exact ⟨fun ⟨⟨m,s⟩,t⟩ => ⟨⟨m,t⟩,s⟩,fun ⟨⟨m,t⟩,s⟩ => ⟨⟨m,s⟩,t⟩⟩

def Reselect (a : Start f facts) (H : M.F) := Chart G (cells a.W) (Rule a.W (writes a) f a.cmp a.P) H

theorem existsReselect (a : Start f facts) (sch : RealClock.Scheme G) : ∃ H, Reselect a H :=
  R5TRBooks.build a.W (writes a) f a.w a.cmp a.P sch a.price.paid

theorem firstAdmits (a : Start f facts) (H : M.F) :
    R5TRBooks.FirstPool a.W (writes a) f a.cmp H start₀ free₀ := by
  rintro d _ l ⟨v,h⟩
  have m := h.1 G.zero
  have dom := ((domainIff a _).mp m.1.1).1
  obtain ⟨st,β,hβ,w⟩ := (domainAt _ _ _ _).mp dom
  have eq := R5TRBooks.unique facts (R5TRBooks.memHead _ _ _ a.writes dom m.2)
    (R5TRBooks.memHead _ _ _ a.writes dom (R5TRBooks.writtenTag facts a.writes st hβ w))
  rcases l with ⟨e,_⟩|⟨_,_,lt⟩
  · exact R5TRBooks.notAbsent a.W hβ (eq.symm.trans e)
  exact R5TRPrice.noFree a.W lt

/-- Every selected position of the restricted first row is actually marked. -/
theorem marked (h : Reselect a H) {v : M.R} (ch : Chosen G a.P (initial a) v) (i : M.N) :
    R5TRBooks.Picked (G:=G) H start₀ free₀ (G.col v i) := by
  have tag : (names a.W).has free₀ := .inr (.inl ⟨_,rfl,rfl⟩)
  refine (R5TRBooks.read h (R5TRPropagate.here G _ _) tag _).mpr
    ⟨.inr (firstAdmits a H),v,?_,i,rfl⟩
  rw [rowAt]; exact ch

theorem seedMothers (h : Reselect a H) (m : M.upper p (mothers a.W H)) : Seeded a p :=
  (writeIff.mp (R5TRBooks.sub h p m)).2

theorem reselected (h : Reselect a H) (fam : ∀ i, M.upper (Rows.mother G (G.col q i)) (mothers a.W H))
    (loc : Located f q u x) (pair : ClosedPair f x y) :
    ∃ i, root G y = root G (G.col (chosen a).choose i) :=
  selected (fun i => seedMothers h (fam i)) loc pair
end
end R5TRClosedSelect
