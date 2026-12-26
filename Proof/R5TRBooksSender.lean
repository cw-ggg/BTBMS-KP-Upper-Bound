import R5TRBooksMinimum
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
variable {W F f} {L H : M.F} {P : Axis M} {a z b : M.R}
local notation "C" => compare W f L

include f in
theorem forward (w : HasW G) (h : Chart G (cells W) (Rule W F f C P) H) (k : M.N) :
    InUnion W H (event G k true) z ↔ BeforeCut W F f H (event G (R.S k) false) z := by
  have u := R5TRPropagate.paid G w
  have l := seqLt G (a:=true) (b:=false) (.inl (G.ar.lt_succ k))
  rw [f.p.succ] at l
  refine ⟨fun t => ?_,fun g => g.2 _ (here G k true) l⟩
  have r := selectedBefore h (here G k true) ((selectedAt W H _ _).mpr t)
  refine ⟨r.1,?_⟩
  intro s hs e
  rcases R5TRPropagate.view G hs with rfl|⟨i,v,rfl⟩
  · exact (notLast G u (here G _ _) e).elim
  rw [←f.p.succ] at e
  rcases Words.beforeNext G ((increasing G u e).resolve_right (by simp)) with lt|rfl
  · exact r.2 _ hs (seqLt G (.inl lt))
  cases v
  · exact r.2 _ hs (seqLt G (.inr ⟨rfl,rfl,rfl⟩))
  exact t

include facts in
theorem sender (w : HasW G) (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P) H) (p : Price W F f P) (tails : Terminal W f L)
    (e : Nest W H f) (one : One W F f L H P a)
    (fin : ∀ k r, (book W F f C H P w a).Sheet R (event G k r) (some k))
    (k : M.N) (r : ((book W F f C H P w a).fibres.row (event G k true)).has z)
    (o : G.edge ((book W F f C H P w a).labels (event G (R.S k) false)) z b)
    (l : (names W).lt b (stamp G a)) :
    (book W F f C H P w a).Sender (event G (R.S k) false) z b := by
  let s := event G k true
  let t := event G (R.S k) false
  have hs := here G k true
  have ht := here G (R.S k) false
  have new := (onSheet W F f w C H P a t z b).mp o
  have old : (Row W F f C H s (stamp G a)).has z := by
    rw [←fibreAt W F f w C H]; exact r
  have before := (forward w h k).mpr new.1
  obtain ⟨y,v,g⟩ := before
  obtain ⟨u,j,m,i,eq⟩ := (read h hs v z).mp g
  have ztag : Tag f z (pos f s z) y := by rw [←eq]; exact (m.1.1 i).2
  have same := unique facts (memHead W F f c old.1.1 ztag) (memHead W F f c old.1.1 old.2)
  subst y
  have carrier (n) : BeforeCut W F f H t (G.col j n) :=
    (forward w h k).mp ⟨_,v,(read h hs v _).mpr ⟨u,j,m,n,rfl⟩⟩
  have down (n) : Less f C t (G.col j (G.succ n)) (G.col j n) := by
    obtain ⟨d,_,x⟩ := total facts c h e ht (carrier n)
    obtain ⟨d',_,x'⟩ := total facts c h e ht (carrier (G.succ n))
    have oldTag (j') := (tagAt W F f w C H P a _ _ _).mpr (m.1.1 j').2
    have y := (tagAt W F f w C H P a _ _ _).mpr x
    have y' := (tagAt W F f w C H P a _ _ _).mpr x'
    have z' : Less f C s (G.col j (G.succ n)) (G.col j n) := m.1.2 n
    unfold Less at z' ⊢
    simp only [s,t,finitePos] at oldTag y y' z' ⊢
    exact Table.compareStep facts (letters W F f facts w L H P a c p.paid tails)
      (n:=k) (carrier n).1 (carrier _).1 (oldTag n) (oldTag _) y y' z'
  exact (blocked facts w c h p tails e one k m (fin _ _) carrier down l
    (memHead W F f c new.1.1 new.2).2 ⟨i,by rw [eq]; exact new.2⟩).elim

end
end R5TRBooks
