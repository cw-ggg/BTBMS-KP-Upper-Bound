import R5TRBooksRead
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRBooks
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate R5WCode R5TRFibres
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) (facts : Facts M) {X : Type} {Γ : Ctx M X}
variable (w : HasW G) (C H : M.F) (P : Axis M)

def graph (G : Ground M) {E : M.R → M.R → Prop} (l : Binary (M:=M) E) :=
  (binary_family G l).choose

omit [LinearOrder M.N] [Zero M.N] in
theorem graphAt (G : Ground M) {E : M.R → M.R → Prop} (l : Binary (M:=M) E) (x y) :
    G.edge (graph G l) x y ↔ E x y := (binary_family G l).choose_spec x y

theorem relLow (s : M.R) : Binary (M:=M) (fun _ z => Less f C s (G.col z G.zero) (G.col z G.one)) :=
  fun _ t => lessLow f C (Real.const _) (G.col_def (real t) (Local.Num.const _))
    (G.col_def (real t) (Local.Num.const _))

def relation (s : M.R) := graph G (E:=fun _ z => Less f C s (G.col z G.zero) (G.col z G.one)) (relLow f C s)

theorem relationAt (s b x y : M.R) : G.edge (relation f C s) b (G.pair x y) ↔ Less f C s x y := by
  unfold relation
  rw [graphAt G (E:=fun _ z => Less f C s (G.col z G.zero) (G.col z G.one)) (relLow f C s), (sides G x y).1, (sides G x y).2]

def live (w : HasW G) := (binary_family G (E:=fun _ => BeforeCut W F f H (last G))
  (fun _ x => beforeLow W F f w (Term.const _) (Real.const _) (real x))).choose

theorem liveAt (b x : M.R) : G.edge (live W F f H w) b x ↔ BeforeCut W F f H (last G) x :=
  (binary_family G (E:=fun _ => BeforeCut W F f H (last G))
    (fun _ x => beforeLow W F f w (Term.const _) (Real.const _) (real x))).choose_spec _ _

def allRows (w : HasW G) (s : M.R) : Pools G :=
  ⟨(graph G (E:=fun b => (Row W F f C H s b).has) (fun b x =>
    (beforeLow W F f w (Term.const _) (Real.const _) (real x)).and
      (tagLow f (real x) (posLow f (Real.const _) (real x)) (real b)))),relation f C s⟩

theorem allAt (s b : M.R) : (allRows W F f C H w s).row b = Row W F f C H s b := by
  refine axisEq ?_ (relationAt f C s b)
  intro x
  exact graphAt G (E:=fun b => (Row W F f C H s b).has) (fun b x =>
    (beforeLow W F f w (Term.const _) (Real.const _) (real x)).and
      (tagLow f (real x) (posLow f (Real.const _) (real x)) (real b))) b x

def fibre (w : HasW G) (b : M.R) : Pools G :=
  ⟨graph G (E:=fun s => (Row W F f C H s b).has) (fun s x =>
    (beforeLow W F f w (Term.const _) (real s) (real x)).and
      (tagLow f (real x) (posLow f (real s) (real x)) (Real.const _))),
    graph G (E:=fun s z => Less f C s (G.col z G.zero) (G.col z G.one))
      (fun s z => lessLow f C (real s) (G.col_def (real z) (Local.Num.const _))
        (G.col_def (real z) (Local.Num.const _)))⟩

theorem fibreAt (s b : M.R) : (fibre W F f C H w b).row s = Row W F f C H s b := by
  apply axisEq
  · intro x
    exact graphAt G (E:=fun s => (Row W F f C H s b).has) (fun s x =>
      (beforeLow W F f w (Term.const _) (real s) (real x)).and
        (tagLow f (real x) (posLow f (real s) (real x)) (Real.const _))) s x
  intro x y
  refine (graphAt G (E:=fun s z => Less f C s (G.col z G.zero) (G.col z G.one))
    (fun s z => lessLow f C (real s) (G.col_def (real z) (Local.Num.const _))
      (G.col_def (real z) (Local.Num.const _))) s (G.pair x y)).trans ?_
  rw [(sides G x y).1,(sides G x y).2]; rfl

def flip (G : Ground M) (E : M.F) := graph G (E:=fun x b => G.edge E b x)
  (fun x b => G.edge_def (Term.const _) b x)

omit [LinearOrder M.N] [Zero M.N] in
theorem flipAt (G : Ground M) (E : M.F) (x b : M.R) :
    G.edge (flip G E) x b ↔ G.edge E b x :=
  graphAt G (E:=fun x b => G.edge E b x) (fun x b => G.edge_def (Term.const _) b x) x b

/-- All fields except focus and its row are independent of the presentation. -/
def book (w : HasW G) (α : M.R) : Table G where
  names := names W
  tie := P
  α := stamp G α
  absent := absent G
  domain := domain W F f
  selected := selected W H
  frozen := lookup f
  compare := C
  fibres := fibre W F f C H w (stamp G α)
  columns := col f
  labels s := flip G (allRows W F f C H w s).carrier
  full := allRows W F f C H w

variable (α : M.R)
local notation "B" => book W F f C H P w α

theorem beforeAt (s x : M.R) : (B).X s x ↔ BeforeCut W F f H s x := by
  simp only [Table.X,book,selectedAt,BeforeCut]

theorem tagAt (x : M.R) (i : M.N) (b : M.R) : (B).tag R x i b ↔ Tag f x i b := by
  simp only [Table.tag,Table.head,Table.nameAt,book,lookupAt,Tag]

theorem onSheet (s x b : M.R) : G.edge ((B).labels s) x b ↔
    BeforeCut W F f H s x ∧ Tag f x (pos f s x) b := by
  refine (flipAt G _ x b).trans ?_
  change ((allRows W F f C H w s).row b).has x ↔ _
  rw [allAt]; rfl

end
end R5TRBooks
