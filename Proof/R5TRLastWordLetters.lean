import R5TRLastWordFront
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRLastWord
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback R5TRSplit
open Primrec (fst snd const)
noncomputable section
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window Table limit)
open R5TRBooks
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R) (D : Frozen G)
variable {D} {u v p : M.R} {a H i k B j : M.N} (facts : Facts M)

include f in
theorem rawEq (h : D.Whole R p a H u) (w : D.Whole R p a B v)
    (e : raw R H i = raw R B j) : G.col u i = G.col v j := by
  rw [h,w]
  unfold Frozen.letter Ground.pack
  dsimp only
  rw [f.p.pack]
  unfold raw at e
  rw [e]

include f in
theorem close (h : D.Whole R p a H u) (e : raw R H i = R.zero) : G.col u i = stop G := by
  rw [h]
  unfold Frozen.letter Ground.pack Ground.zero
  dsimp only
  rw [f.p.pack,f.p.zero,if_pos e]

include f in
theorem start (h : D.Whole R p a H u) (e : raw R H i = R.S R.zero) :
    G.col u i = embed G (stop G) := by
  have t : program pr_token R (G.pack H i) = G.one := by
    unfold Ground.pack Ground.one Ground.succ Ground.zero
    rw [f.p.pack,f.p.succ,f.p.zero]; exact e
  rw [h]
  unfold Frozen.letter
  dsimp only
  rw [t,if_neg (G.ar.succ_ne _),if_pos rfl]

def named (G : Ground M) (b : M.R) := embed G (embed G (G.pair (G.numeral G.zero) b))

include f facts in
theorem earlier (h : D.Whole R p a H u) (e : raw R H i = R.S (R.S k))
    (l : k < owner R a) : G.col u i = named G (G.col (D.data p) k) := by
  have t : program pr_token R (G.pack H i) = G.succ (G.succ k) := by
    unfold Ground.pack Ground.succ
    rw [f.p.pack,f.p.succ]; exact e
  have diff : program Frozen.pr_diff R (G.pack (G.succ (G.succ k)) (G.succ G.one)) = k := by
    unfold Ground.pack Ground.one Ground.succ Ground.zero
    rw [f.p.pack,f.p.succ,f.p.zero]
    exact transfer facts R (P:=fun A z => program Frozen.pr_diff A
      (A.pair (A.S (A.S z)) (A.S (A.S A.zero))) = z) (by track_pr)
      (by intro b; action_std; omega) k
  have ne : G.succ (G.succ k) ≠ G.one := fun h => G.ar.succ_ne _ (G.ar.succ_inj h)
  rw [h]
  unfold Frozen.letter
  dsimp only
  have lt : M.pred lessIndex k (G.succ (program pr_number R a)) := by
    rw [R.less,Ground.succ,f.p.succ]; exact l
  rw [t,if_neg (G.ar.succ_ne _),if_neg ne,diff,if_pos lt]; rfl

variable {f} {W : Window G} {F : M.F} {x b : M.R}
local notation "A" => frozen W f facts
local notation "K" => Table.key (G:=G)

theorem query (c : Chart G (axis W) (Update f) F) (w : Written G (axis W) F p)
    (r : Ref f p k b) : G.col ((A).data p) k = b := by
  have t := ((binary_family G (allLow W f)).choose_spec p _).mp
    ((A).single p).choose_spec.1 k
  exact (querySingle W f facts p k).unique t (.inl ⟨r,refMem c w r⟩)

theorem namedAt (c : Chart G (axis W) (Update f) F) (d : M.upper x (domain W F f))
    (r : Reads f A (K x j) u) (e : R5TRPropagate.entry R (col f x) j = R.S (R.pair k H))
    (t : Ref f (G.col x G.zero) k b) : G.col u (R.S R.zero) = named G b := by
  obtain ⟨z,w⟩ := (domainAt W F f _).mp d
  obtain ⟨s,a,g,y,h⟩ := R5TRBooks.source f z
  have q := query facts c w t
  rw [y,aliasMother] at q
  obtain ⟨_,_,_,rfl,_,rfl,l,_⟩ := R5TRTrack.parent R facts (f.p.valid s)
    ((slot_of_column R facts h j).trans e)
  rw [←q]
  refine earlier f facts ((onSource y h).mp r) ((frontAt R facts _ _ _ _ _ R.zero e).1) ?_
  rw [owner,R.s,R.M.lt_next_iff,R.M.next]; exact l
end
end R5TRLastWord
