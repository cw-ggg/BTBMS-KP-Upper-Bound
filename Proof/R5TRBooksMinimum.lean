import R5TRBooksExit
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
variable {W F f} {L H : M.F} {P : Axis M} {s a u : M.R}
local notation "C" => compare W f L

theorem hitLow (f : Frame path R) (s u : M.R) : Unary (M:=M) (Hit f s u) := by
  intro _ _ _ b
  refine exN ?_
  intro _ _ _ r _ i
  have x := G.col_def (Real.const u) (num i)
  exact tagLow f x (posLow f (Real.const _) x) (real (r.real b))

theorem minimum {b : M.R} (l : (names W).lt b (stamp G a)) (t : (names W).has b)
    (g : Hit f s u b) : ∃ d, (names W).has d ∧ (names W).lt d (stamp G a) ∧ Smallest W f s u d := by
  obtain ⟨D,v⟩ := unary_family G.low (hitLow f s u)
  have p := namesPaid W
  obtain ⟨d,e,k,m'⟩ := p.wf D ⟨b,t,(v _).mpr g⟩
  refine ⟨d,e,?_,(v _).mp k,fun y h q z => m' y h q ((v _).mpr z)⟩
  rcases p.order.tri _ _ e t with r|rfl|r
  · exact p.order.trans _ _ _ e t (.inr (stamped W _)) r l
  · exact l
  exact (m' _ t r ((v _).mpr g)).elim

include facts in
theorem blocked (w : HasW G) (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P) H) (p : Price W F f P) (tails : Terminal W f L)
    (e : Nest W H f) (one : One W F f L H P a) (k : M.N)
    (chosen : Chosen G P (Row W F f C H (event G k true) (stamp G a)) u)
    (v : (book W F f C H P w a).Sheet R (event G (R.S k) false) (some (R.S k)))
    (carrier : ∀ i, BeforeCut W F f H (event G (R.S k) false) (G.col u i))
    (down : ∀ i, Less f C (event G (R.S k) false) (G.col u (G.succ i)) (G.col u i))
    {b : M.R} (l : (names W).lt b (stamp G a)) (t : (names W).has b)
    (g : Hit f (event G (R.S k) false) u b) : False := by
  let r := event G (R.S k) false
  let z := G.col u
  obtain ⟨d,hd,lt,m'⟩ := minimum l t g
  have stay (i) (y : Tag f (z i) (pos f r (z i)) d) :
      Tag f (z (G.succ i)) (pos f r (z (G.succ i))) d := by
    obtain ⟨j,hj,o⟩ := total facts c h e (here G (R.S k) false) (carrier (G.succ i))
    rcases (namesPaid W).order.tri _ _ hj hd with q|rfl|q
    · exact (m'.2 _ hj q ⟨_,o⟩).elim
    · exact o
    have a' : Lex W f L (z i,pos f r (z i)) (z (G.succ i),pos f r (z (G.succ i))) :=
      (lexStep facts).mpr (.inl ⟨d,j,⟨y,hd⟩,⟨o,hj⟩,.inl q⟩)
    exact (lexIrr facts tails (lexTrans facts tails a' ((compareAt W f L _ _ _ _).mp (down i)))).elim
  have bad := badTail facts stay carrier down
  obtain ⟨i,y⟩ := m'.1
  obtain ⟨v₀,y₀,_⟩ := bad i y
  have defn : (Row W F f C H r d).Defined := by
    rw [←readInput W F f w C]; exact (input W F f C w).defined _ _
  obtain ⟨q,j,_⟩ := chooseBad G P _ p.paid defn (fun x h' => p.support _ h'.1.1) ⟨v₀,y₀⟩
  obtain ⟨n,m,g',l',o⟩ := one k u d q chosen m' lt j
  have tr : R5TRReadback.Transitive (Row W F f C H r d) := by
    rw [←allAt W F f w C H]; exact v.trans d
  have good' := R5TRPropagate.cheaper j ⟨carrier n,g'⟩
    ((compareAt W f L _ _ _ _).mpr o) l' tr
  exact good'.2 (bad n g')

end
end R5TRBooks
