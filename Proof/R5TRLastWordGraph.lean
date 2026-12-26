import R5TRLastWordTape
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

def block (s a c j : M.N) := cutRoot R c j (trunk R (f.p.stateAt s) a)

theorem blockLow {s a c j : X → M.N} (u : Local.Num Γ s) (v : Local.Num Γ a)
    (w : Local.Num Γ c) (k : Local.Num Γ j) :
    Local.Num Γ (fun i => block f (s i) (a i) (c i) (j i)) := by
  have z := appLow (R:=R) (program_pr pr_level) ((f.stateLow u).pair G v)
  have l := appLow (R:=R) Raw.PR.id.right v
  have p := appLow (R:=R) (program_pr pr_lead) (appLow (R:=R) (program_pr pr_source) (z.pair G l))
  have r := appLow (R:=R) (program_pr pr_boundary) (z.pair G (l.pair G p))
  have b := appLow (R:=R) (program_pr pr_portion) (z.pair G ((l.next G).pair G r))
  have t := appLow (R:=R) (program_pr pr_spliceRoot) (w.pair G (k.pair G b))
  unfold block cutRoot trunk part untilAt parentAt readCol levelAt
  rw [←f.p.pack,←f.p.succ]; exact t

/-- The key is the original static alias paired with the *current* slot. -/
def Reads (k y : M.R) := ∃ x s a j d,
  k = Table.key (G:=G) x j ∧ x = name G s a (limit R (col f x)) d ∧
  program pr_column R (R.pair (f.p.stateAt s) a) = R.S (col f x) ∧
  D.Whole R (G.col x G.zero) a (block f s a (col f x) j) y

theorem readsLow : Binary (M:=M) (Reads f D) := by
  intro _ _ _ _ k y
  refine exR ?_
  intro _ _ _ p _ x
  refine exN ?_
  intro _ _ _ q _ s
  refine exN ?_
  intro _ _ _ r _ a
  refine exN ?_
  intro _ _ _ t _ j
  refine exR ?_
  intro _ _ _ l _ d
  have ar := t.trans l
  have sr := r.trans ar
  have xr := q.trans sr
  have kr := p.trans xr
  have b := real (xr.real x)
  have c := colLow f b
  have u := num (sr.num s)
  have v := num (ar.num a)
  have w := num (l.num j)
  have h := (appLow (R:=R) (program_pr pr_column) ((f.stateLow u).pair G v)).eq (c.next G)
  simp only [Ground.pack,Ground.succ,f.p.pack,f.p.succ] at h
  exact ((real (kr.real k)).eq (b.pair G (w.numeral G))).and
    ((b.eq (nameLow u v (appLow (R:=R) (program_pr R5TRPropagate.pr_zeros) c) (real d))).and
      (h.and (D.wholeLow R (G.col_def b (Local.Num.const _)) v (blockLow f u v c w)
        (real (kr.real y)))))

def table := (binary_family G (readsLow f D)).choose

theorem readAt (k y : M.R) : G.edge (table f D) k y ↔ Reads f D k y :=
  (binary_family G (readsLow f D)).choose_spec _ _

variable {f D} {k x y z : M.R} {s a j c : M.N} {d : M.R}

theorem single (h : Reads f D k y) (v : Reads f D k z) : y = z := by
  obtain ⟨x,s,a,j,d,rfl,e,_,g⟩ := h
  obtain ⟨_,_,_,_,_,t,u,_,w⟩ := v
  obtain ⟨rfl,b⟩ := G.pair_eq t
  obtain rfl := G.numeral_inj b
  obtain ⟨rfl,rfl,_,rfl⟩ := nameInj (e.symm.trans u)
  exact (D.existsWhole ..).unique g w

theorem onSource (e : x = name G s a (limit R c) d)
    (h : program pr_column R (R.pair (f.p.stateAt s) a) = R.S c) :
    Reads f D (Table.key (G:=G) x j) y ↔ D.Whole R (mother G s a d) a (block f s a c j) y := by
  have eq : col f x = c := by
    obtain ⟨_,_,_,u,t⟩ := R5TRBooks.source f (x:=x) ⟨c,s,a,d,e,h⟩
    obtain ⟨rfl,rfl,_,rfl⟩ := nameInj (e.symm.trans u)
    exact R.succ_injective (t.symm.trans h)
  have p : G.col x G.zero = mother G s a d := by rw [e,aliasMother]
  constructor
  · rintro ⟨_,_,_,_,_,t,u,_,w⟩
    obtain ⟨rfl,b⟩ := G.pair_eq t
    obtain rfl := G.numeral_inj b
    obtain ⟨rfl,rfl,_,rfl⟩ := nameInj (e.symm.trans u)
    rwa [p,eq] at w
  intro g
  exact ⟨x,s,a,j,d,rfl,by rwa [eq],by rwa [eq],by rwa [p,eq]⟩

theorem available (D : Frozen G) (h : Static f x) (j : M.N) :
    ∃! y, G.edge (table f D) (Table.key (G:=G) x j) y := by
  obtain ⟨c,s,a,d,e,t⟩ := h
  simp only [readAt,onSource e t]
  exact D.existsWhole ..

theorem mem (h : Reads f D k y) (i : M.N) : D.alphabet.has (G.col y i) := by
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := h
  rw [g]; exact D.letterMem ..
end
end R5TRLastWord
