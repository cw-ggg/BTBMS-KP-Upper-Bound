import R5TRPriceInsert
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRPrice
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks
open scoped R5WCode
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {X : Type} {Γ : Ctx M X}
  {W : Window G} {F H C : M.F} {P : Axis M} {x y z q tok t : M.R}
variable {v b u : M.R} {L : M.F} {w : HasW G}
variable {k i : M.N} (facts : Facts M)
open OneY.PairPTO OneY.PairPTO.Calibration Encodable Denumerable
open GapStudy.ThreeSort.Arithmetic OmegaY.PTO.Sentence
open R5TRLastWord (named)
variable {s a r n j : M.N} {e g h : M.R} {D : Frozen G}
local notation "D₀" => frozen W f facts
local notation "dist" => sub R (program pr_number R r) (program pr_number R a)
open R5TRSplit (raw)
variable {l N : M.N}

omit [LinearOrder M.N] [Zero M.N] in
theorem noBeforeStop (D : Frozen G) (x) : ¬D.alphabet.lt x (stop G) := by
  rintro (⟨_,⟨_,_,e⟩|⟨_,_,p,_⟩⟩|⟨_,⟨_,_,e⟩,_⟩)
  · exact R5TRSplit.apart G _ _ e.symm
  · exact p.1 rfl
  exact R5TRSplit.apart G _ _ e.symm

/-- Only nonzero raw tokens must align in the original sender. For every
other position the inserted child contributes the least letter. -/
theorem Ancestor.fitBound (anc : Ancestor f x y) (c : Chart G (axis W) (Update f) F)
    (dy : M.upper y (domain W F f)) (ex : G.col x G.zero = mother G s r e)
    (ey : G.col y G.zero = mother G s a g) (hx : (D₀).Whole R (G.col x G.zero) r n u)
    (hy : (D₀).Whole R (G.col y G.zero) a N v)
    (fit : ∀ i, raw R n (R.S i) ≠ R.zero → raw R N (add R l i) = raw R n (R.S i))
    (before : ∀ i, i < l → G.col z i = G.col v i)
    (copy : ∀ i, shift G R dist (G.col u (R.S i)) (G.col z (add R l i))) : ¬(D₀).Lt v z := by
  rintro ⟨i,_,lt⟩
  have hv : Legal D₀ v := fun j => by rw [hy]; exact (D₀).letterMem ..
  have le : l ≤ i := le_of_not_gt (fun t => (D₀).alphabetPaid.order.irrefl _ (hv i)
    (by rwa [before i t] at lt))
  obtain ⟨j,rfl⟩ := decompose (R:=R) facts le
  have p := copy j
  by_cases z' : raw R n (R.S j) = R.zero
  · rw [R5TRLastWord.close f hx z'] at p
    have e := ((shiftStrict (R:=R) facts D₀ (dist)).one (stop G) (.inl ⟨_,rfl,rfl⟩)).unique p
      (.inl ⟨_,rfl,rfl⟩)
    rw [e] at lt
    exact noBeforeStop _ _ lt
  obtain ⟨b,t',_⟩ := (D₀).existsWhole R (G.col y G.zero) a n
  have eq := R5TRLastWord.rawEq f hy t' (fit j z')
  have hz := (shiftStrict (R:=R) facts D₀ (dist)).mem _ _
    (by rw [hx]; exact (D₀).letterMem ..) p
  have irr := (D₀).alphabetPaid.order.irrefl _ hz
  rcases anc.promoteAt facts c dy ex ey hx t' p with e|u'
  · exact irr (by rwa [eq,←e] at lt)
  rw [←eq] at u'
  exact irr ((D₀).alphabetPaid.order.trans _ _ _ hz (hv _) hz u' lt)

theorem Ancestor.fitCover (anc : Ancestor f x y) (c : Chart G (axis W) (Update f) F)
    (dy : M.upper y (domain W F f)) (ex : G.col x G.zero = mother G s r e)
    (ey : G.col y G.zero = mother G s a g) (hx : (D₀).Whole R (G.col x G.zero) r n u)
    (hy : (D₀).Whole R (G.col y G.zero) a N v)
    (fit : ∀ i, raw R n (R.S i) ≠ R.zero → raw R N (add R l i) = raw R n (R.S i))
    (base : ¬(D₀).Lt v (G.col z G.zero)) (last' : (D₀).Lt v (G.col z k))
    (mem : ∀ i, i ≤ k → Legal D₀ (G.col z i))
    (trace : ∀ i, i < k → G.col u R.zero = G.col (G.col z i) R.zero ∧
      (∀ j, j < l → G.col v j = G.col (G.col z (G.succ i)) j) ∧
      ∀ j, shift G R dist (G.col (G.col z i) (R.S j))
        (G.col (G.col z (G.succ i)) (add R l j))) : Cover D₀ R dist u v := by
  have hu : Legal D₀ u := fun i => by rw [hx]; exact (D₀).letterMem ..
  have hv : Legal D₀ v := fun i => by rw [hy]; exact (D₀).letterMem ..
  obtain ⟨w,hw,p,m'⟩ := insertExists (f:=f) facts hu hv (dist) l
  refine ⟨l,w,z,k,hw,anc.fitBound facts c dy ex ey hx hy fit p m',base,last',mem,?_⟩
  intro i hi
  obtain ⟨o,t',step'⟩ := trace i hi
  exact ⟨o,fun j le => (p _ le).trans (t' _ le),fun j => ⟨m' j,step' j⟩⟩

end
end R5TRPrice
