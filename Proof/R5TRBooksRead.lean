import R5TRBooksSelection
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
variable {W F f} {C H D : M.F} {P : Axis M} {s b : M.R}

omit [LinearOrder M.N] [Zero M.N] in
theorem priorCell (e : Earlier G (cells W) H (G.pair s b) D) {t d : M.R}
    (u : (old G).has t) (v : (names W).has d)
    (r : (old G).lt t s ∨ t = s ∧ (names W).lt d b) (x : M.R) :
    G.edge D (G.pair t d) x ↔ G.edge H (G.pair t d) x := by
  rw [e.read]
  exact ⟨And.left,fun a => ⟨a,⟨_,_,rfl,u,v⟩,⟨_,_,_,_,rfl,rfl,r⟩⟩⟩

theorem sameRow (f : Frame path R) (F C : M.F) (e : Earlier G (cells W) H (G.pair s b) D)
    (a : M.R) : Row W F f C D s a = Row W F f C H s a := by
  refine axisEq ?_ (fun _ _ => Iff.rfl)
  intro x
  refine and_congr (and_congr_right fun _ => ?_) Iff.rfl
  apply forall_congr'
  intro t
  apply forall_congr'
  intro u
  apply forall_congr'
  intro l
  exact exists_congr fun d => and_congr_right fun v => priorCell e u v (.inl l) _

omit [LinearOrder M.N] [Zero M.N] in
theorem sameKeep (F : M.F) (e : Earlier G (cells W) H (G.pair s b) D)
    (u : (old G).has s) (v : (names W).has b) : Keep W F D s b ↔ Keep W F H s b := by
  have m (q) : Mothers W D s b q ↔ Mothers W H s b q := by
    refine forall_congr' fun i => exists_congr fun d => exists_congr fun x =>
      and_congr_right fun h => and_congr_right fun l => and_congr Iff.rfl ?_
    exact priorCell e u h (.inr ⟨rfl,l⟩) _
  simp only [Keep,m]
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun h =>
    forall_congr' fun l => priorCell e h v (.inl l) _

theorem read (c : Chart G (cells W) (Rule W F f C P) H)
    (u : (old G).has s) (v : (names W).has b) (x : M.R) :
    Picked (G:=G) H s b x ↔ Win W F f C P H s b x := by
  obtain ⟨D,e,g⟩ := c (G.pair s b) ⟨_,_,rfl,u,v⟩
  rw [Picked,g]
  simp only [Rule,(sides G s b).1,(sides G s b).2,Win,Admits,FirstPool,
    sameRow f F C e,sameKeep F e u v]
  refine ⟨?_,fun t => .inr ⟨_,rfl,t⟩⟩
  rintro (⟨a,_⟩|⟨y,a,h⟩)
  · exact (G.ar.succ_ne _ (G.numeral_inj (G.pair_eq a).1)).elim
  obtain rfl := (G.pair_eq a).2
  exact h

theorem flag (c : Chart G (cells W) (Rule W F f C P) H)
    (u : (old G).has s) (v : (names W).has b) :
    G.edge H (G.pair s b) (stop G) ↔ Keep W F H s b := by
  obtain ⟨D,e,g⟩ := c (G.pair s b) ⟨_,_,rfl,u,v⟩
  rw [g]
  simp only [Rule,(sides G s b).1,(sides G s b).2,sameKeep F e u v]
  refine ⟨?_,fun t => .inl ⟨trivial,t⟩⟩
  rintro (⟨_,a⟩|⟨_,a,_⟩)
  · exact a
  exact (G.ar.succ_ne _ (G.numeral_inj (G.pair_eq a.symm).1)).elim

variable (W H)
def selected := (binary_family G (E:=InUnion W H)
  (fun t x => unionLow W (Term.const _) (real t) (real x))).choose

omit [LinearOrder M.N] [Zero M.N] in
theorem selectedAt (t x : M.R) : G.edge (selected W H) t x ↔ InUnion W H t x :=
  (binary_family G (E:=InUnion W H)
    (fun t x => unionLow W (Term.const _) (real t) (real x))).choose_spec _ _

variable {W H}

theorem selectedBefore (c : Chart G (cells W) (Rule W F f C P) H)
    (u : (old G).has s) {x : M.R} (v : G.edge (selected W H) s x) :
    BeforeCut W F f H s x := by
  obtain ⟨d,h,z⟩ := (selectedAt W H s x).mp v
  obtain ⟨_,y,t,i,rfl⟩ := (read c u h x).mp z
  exact (t.1.1 i).1

/-- Only a bad fibre matters for retention. For such a fibre, checking
its mothers in this and previous cuts suffices. -/
theorem retain (c : Chart G (cells W) (Rule W F f C P) H)
    (w : HasW G) {q tok : M.R} (t : G.edge (tokens W F) q tok)
    (moms : ∀ r, (old G).has r → Mothers W H r (stamp G (G.pair q tok)) q) :
    ∀ r, (old G).has r → Keep W F H r (stamp G (G.pair q tok)) := by
  have h := R5TRPropagate.paid G w
  refine h.wf.simple G.low (keepLow W F w (Term.const H) (real (realId M)) (Real.const _)) ?_
  exact fun _ u ih => ⟨⟨q,tok,rfl,t,moms _ u⟩,fun _ v l =>
    (flag c v (.inr (stamped W _))).mpr (ih _ v l)⟩

end
end R5TRBooks
