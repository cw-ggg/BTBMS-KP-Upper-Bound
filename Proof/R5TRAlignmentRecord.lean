import R5TRAlignmentRead
import R5TRTrackRecord

/-! A physical position is a time, an absolute column, and a slot in that column. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TRAlignment
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRClock
open R5WCode Encodable Denumerable
open OmegaY.PTO.Gap.SetTree (Term pair_inj)
noncomputable section

open Primrec in
theorem pr_relative : Primrec (fun z : Slot × Addr =>
    (z.2.1.drop (heightPath z.1).length,z.2.2)) :=
  (Primrec.list_drop.comp (Primrec.list_length.comp (pr_heightPath.comp fst))
    (fst.comp snd)).pair (snd.comp snd)

variable {M : Model} {m : ℕ} {G : Ground M} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}

theorem relative (facts : Facts M) {a j b : M.N} (h : InHeight R (R.pair a j) b) :
    under R a j (program pr_relative R (R.pair (R.pair a j) b)) = b := by
  have s := Raw.PR.id.left
  have law := (((program_pr pr_heightPath).comp s).eq (program_pr pr_slice)).imp
    (((program_pr pr_nest).comp (s.pair (program_pr pr_relative))).eq Raw.PR.id.right)
  have t := transfer facts R law (by
    intro z
    track_std
    rw [unpair (α:=Slot) (β:=Addr),encode_injective.eq_iff]
    intro e
    rw [←encode_ofNat (α:=Addr) (U.right z)]
    simp only [ofNat_encode,encode_injective.eq_iff]
    unfold nest
    rw [←List.singleton_append,← List.append_assoc]
    change (heightPath _ ++ _,_) = _
    conv_lhs => lhs; lhs; rw [e]
    rw [List.take_append_drop]) (R.pair (R.pair a j) b)
  simp only [R.left_pair,R.right_pair] at t
  exact t h

structure Frame (path : R5TRClock.Path m G) (R : RawModel M.pred) where
  p : R5TRTrack.Path R m G
  state : p.stateAt = path.state
  graph : p.graph = path.graph

namespace Frame
variable (f : Frame path R)

def At (i a j k H : M.N) := cell R (f.p.stateAt i) a j k H

def Points (i b l a : M.N) := ∃ q J, f.At i b l (R.S q) J ∧
  program pr_resolve R (R.pair b q) = R.S a

theorem actual (facts : Facts M) {i a j k H : M.N} (h : f.At i a j k H) :
    (readings path).height i (addr R a j) = H := by
  change R5TRRank.down.get G.ar.raw (G.ar.raw.pair (path.state i) _) = _
  rw [R5TRRank.down.agree G.ar.raw R.toRaw,f.p.pack,←f.state]
  exact (readCell facts h).2

theorem returned (facts : Facts M) {i a j k H b l q J : M.N}
    (src : f.At i a j k H) (inside : InHeight R (R.pair a j) b)
    (dst : f.At i b l (R.S q) J) (res : program pr_resolve R (R.pair b q) = R.S a) :
    let v := readings path
    let r := addr R (program pr_relative R (R.pair (R.pair a j) b)) l
    v.height i (addr R a j) = H ∧ v.label (G.pack H r) = v.host (addr R a j) ∧
      v.down (G.pack H r) = J := by
  let c := program pr_relative R (R.pair (R.pair a j) b)
  have h : cell R H c l (R.S q) J := by
    unfold cell
    rw [←underCell facts src,relative facts inside]
    exact dst
  have u := readCell facts h
  refine ⟨f.actual facts src,?_⟩
  change R5TRRank.label.get G.ar.raw (G.ar.raw.pair H (addr R c l)) =
    R5TRRank.host.get G.ar.raw (addr R a j) ∧
    R5TRRank.down.get G.ar.raw (G.ar.raw.pair H (addr R c l)) = J
  rw [R5TRRank.label.agree G.ar.raw R.toRaw, R5TRRank.host.agree G.ar.raw R.toRaw,
    R5TRRank.down.agree G.ar.raw R.toRaw,f.p.pack,hostNumber facts,resolveNumber facts res]
  exact u

theorem firstPoints (facts : Facts M) {i a c k H : M.N}
    (col : program pr_column R (R.pair (f.p.stateAt i) a) = R.S c)
    (cut : program pr_first R (program pr_cut R c) = R.S (R.pair k H)) :
    ∃ b d, Link R (f.p.stateAt i) a b ∧ program pr_column R (R.pair (f.p.stateAt i) b) = R.S d ∧
      program pr_number R b < program pr_number R a ∧
      f.At i a (program pr_skip R c) k H ∧ f.Points i a (program pr_skip R c) b := by
  obtain ⟨b,d,t,g,e,l⟩ := register R facts (f.p.valid i) col cut
  have h := slot_of_column R facts col (program pr_skip R c)
  rw [←(firstLaw R facts c).2.2.2,cut] at h
  refine ⟨b,d,t,g,l,h,program pr_number R b,H,?_,?_⟩
  · rw [←e]; exact h
  obtain ⟨_,_,_,q,_,_,_,r⟩ := t
  rwa [resolveNumber facts r]

theorem recordPoints (facts : Facts M) (t : Record f.p) {i j l H : M.N}
    (lt : i < t.last) (h : InHeight R (R.pair (t.addr i) j) (t.addr (R.M.S i)))
    (dst : f.At t.time t.tip l (R.S (program pr_number R (t.addr i))) H) :
    InHeight R (R.pair (t.addr i) j) t.tip ∧ f.Points t.time t.tip l (t.addr i) := by
  obtain ⟨v,r,_⟩ := t.locate facts lt h dst
  exact ⟨v,_,_,dst,r⟩

variable {X : Type} {Γ : Ctx M X} {i a j k H : X → M.N}

theorem appLow {F : Raw.Func} (h : Raw.PR F) (v : Local.Num Γ i) :
    Local.Num Γ (fun w => F R (i w)) := by
  obtain ⟨c,_,e⟩ := h
  constructor
  intro Y Δ π d y t
  refine ((v.comp d).rel (num t) (Raw.runIndex c)).congr fun w => ?_
  rw [R.graph,R.run_iff (e R _),eq_comm]; rfl

theorem stateLow (v : Local.Num Γ i) : Local.Num Γ (fun w => f.p.stateAt (i w)) := by
  constructor
  intro Y Δ π d y t
  exact (((v.comp d).pair G (num t)).mem (Real.const f.p.graph)).congr (fun _ => f.p.states _ _)

theorem atLow (u : Local.Num Γ i) (v : Local.Num Γ a) (w : Local.Num Γ j)
    (r : Local.Num Γ k) (s : Local.Num Γ H) :
    Simple Γ (fun z => f.At (i z) (a z) (j z) (k z) (H z)) := by
  unfold At cell
  rw [←f.p.pack,←f.p.succ]
  exact (appLow (R:=R) (program_pr pr_slot) ((f.stateLow u).pair G (v.pair G w))).eq
    ((r.pair G s).next G)

theorem pointsLow (u : Local.Num Γ i) (v : Local.Num Γ a) (w : Local.Num Γ j)
    (r : Local.Num Γ k) : Simple Γ (fun z => f.Points (i z) (a z) (j z) (k z)) := by
  refine exN ?_
  intro Y Δ π d q t
  refine exN ?_
  intro Z Θ ρ e J h
  have l := d.trans e
  have qn := num (e.num t)
  apply Simple.and
  · rw [←f.p.succ]
    exact f.atLow (u.comp l) (v.comp l) (w.comp l) (qn.next G) (num h)
  rw [←f.p.pack,←f.p.succ]
  exact (appLow (R:=R) (program_pr pr_resolve) ((v.comp l).pair G qn)).eq ((r.comp l).next G)

include f in
theorem inLow (v : Local.Num Γ a) (w : Local.Num Γ j) (r : Local.Num Γ k) :
    Simple Γ (fun z => InHeight R (R.pair (a z) (j z)) (k z)) := by
  unfold InHeight
  have p := v.pair G w
  have t := (appLow (R:=R) (program_pr pr_heightPath) p).eq
    (appLow (R:=R) (program_pr pr_slice) (p.pair G r))
  unfold Ground.pack at t
  rw [f.p.pack] at t
  exact t

/-- The right real stores any unchanged registration or frozen data. -/
def mother (G : Ground M) (i a : M.N) (d : M.R) := G.pair (G.numeral (G.pack i a)) d

def name (G : Ground M) (i a j : M.N) (d : M.R) := G.pair (mother G i a d) (G.numeral j)

omit [LinearOrder M.N] [Zero M.N] in
theorem nameInj {s a j t b l : M.N} {d e : M.R} (h : name G s a j d = name G t b l e) :
    s = t ∧ a = b ∧ j = l ∧ d = e := by
  obtain ⟨p,q⟩ := G.pair_eq h
  obtain ⟨r,v⟩ := G.pair_eq p
  obtain ⟨u,w⟩ := pair_inj G.ar (G.numeral_inj r)
  exact ⟨u,w,G.numeral_inj q,v⟩

omit [LinearOrder M.N] [Zero M.N] in
theorem nameLow {d : X → M.R} (u : Local.Num Γ i) (v : Local.Num Γ a) (w : Local.Num Γ j)
    (r : Real Γ d) : Real Γ (fun z => name G (i z) (a z) (j z) (d z)) :=
  (((u.pair G v).numeral G).pair G r).pair G (w.numeral G)

def grade (G : Ground M) (n : ℕ) := OmegaY.PTO.Sentence.num G.ar.raw (n+1)

def Source (n : ℕ) (u : M.R) (s a j : M.N) :=
  (∃ x d, u = G.pair x (name G s a j d)) ∧
  ∃ k H, f.At s a j k H ∧ (readings path).level H = grade G n

def Returns (n : ℕ) (u t : M.R) := ∃ s a j b l, f.Source n u s a j ∧
  InHeight R (R.pair a j) b ∧ f.Points s b l a ∧ ∃ d, t = name G s b l d

def Residual (t y : M.R) := ∃ s b l, (∃ d, t = name G s b l d) ∧
  ∃ k J, f.At s b l k J ∧ y = G.numeral ((readings path).level J)

theorem levelLow (R : RawModel M.pred) (v : Local.Num Γ H) : Local.Num Γ (fun z => (readings path).level (H z)) := by
  change Local.Num Γ (fun z => R5TRRank.level.get G.ar.raw (H z))
  rw [R5TRRank.level.agree G.ar.raw R.toRaw]
  exact appLow (R:=R) R5TRRank.level.pr v

theorem sourceLow (n : ℕ) {x : X → M.R} (h : Real Γ x) (u : Local.Num Γ i)
    (v : Local.Num Γ a) (w : Local.Num Γ j) :
    Simple Γ (fun z => f.Source n (x z) (i z) (a z) (j z)) := by
  refine Simple.and (exR ?_) (exN ?_)
  · intro Y Δ π b y e
    refine exR ?_
    intro Z Θ ρ c d r
    have p := b.trans c
    exact (h.comp p).eq ((real (c.real e)).pair G
      (nameLow (u.comp p) (v.comp p) (w.comp p) (real r)))
  intro Y Δ π b y e
  refine exN ?_
  intro Z Θ ρ c d r
  have p := b.trans c
  exact (f.atLow (u.comp p) (v.comp p) (w.comp p) (num (c.num e)) (num r)).and
    ((levelLow (path:=path) R (num r)).eq (Local.Num.const _))

theorem returnsLow (n : ℕ) : Binary (M:=M) (f.Returns n) := by
  intro X Γ x y h g
  refine exN ?_
  intro _ _ _ p _ u
  refine exN ?_
  intro _ _ _ q _ v
  refine exN ?_
  intro _ _ _ r _ w
  refine exN ?_
  intro _ _ _ d _ b
  refine exN ?_
  intro _ _ _ e _ l
  have c := d.trans e
  have k := r.trans c
  have z := q.trans k
  have s := num (z.num u)
  have a := num (k.num v)
  have j' := num (c.num w)
  have b' := num (e.num b)
  have m' := p.trans z
  refine (f.sourceLow n (real (m'.real h)) s a j').and ((f.inLow a j' b').and
    ((f.pointsLow s b' (num l) a).and (exR ?_)))
  intro _ _ _ t _ o
  exact (real ((m'.trans t).real g)).eq (nameLow (s.comp t) (b'.comp t) (num (t.num l)) (real o))

theorem residualLow : Binary (M:=M) f.Residual := by
  intro X Γ x y h g
  refine exN ?_
  intro _ _ _ p _ u
  refine exN ?_
  intro _ _ _ q _ v
  refine exN ?_
  intro _ _ _ r _ w
  have m' := p.trans (q.trans r)
  have s := num ((q.trans r).num u)
  have a := num (r.num v)
  have j' := num w
  refine Simple.and (exR ?_) (exN ?_)
  · intro _ _ _ t _ o
    exact (real ((m'.trans t).real h)).eq (nameLow (s.comp t) (a.comp t) (j'.comp t) (real o))
  intro _ _ _ c _ e
  refine exN ?_
  intro _ _ _ d _ t
  have l := c.trans d
  exact (f.atLow (s.comp l) (a.comp l) (j'.comp l) (num (d.num e)) (num t)).and
    ((real ((m'.trans l).real g)).eq ((levelLow (path:=path) R (num t)).numeral G))

/-- One residual family for every grade and every internal time. -/
def residual := (binary_family G f.residualLow).choose

def returns (n : ℕ) := (binary_family G (f.returnsLow n)).choose

theorem returns_iff (n : ℕ) (u t : M.R) : G.edge (f.returns n) u t ↔ f.Returns n u t :=
  (binary_family G (f.returnsLow n)).choose_spec u t

theorem residual_iff (t y : M.R) : G.edge f.residual t y ↔ f.Residual t y :=
  (binary_family G f.residualLow).choose_spec t y

theorem residualAt {s b l k J : M.N} (e : f.At s b l k J) (d y : M.R) :
    G.edge f.residual (name G s b l d) y ↔ y = G.numeral ((readings path).level J) := by
  rw [f.residual_iff]
  constructor
  · rintro ⟨t,c,h,⟨d',z⟩,p,H,u,rfl⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := nameInj z
    have eq := congrArg R.right (R.succ_injective (Eq.trans (Eq.symm u) e))
    rw [R.right_pair,R.right_pair] at eq
    rw [eq]
  exact fun h => ⟨_,_,_,⟨_,rfl⟩,_,_,e,h⟩

/-- Every edge, even before selection, has the very same source time, outer
slot and inner slot on the two sides. The residual is single-valued there. -/
theorem recover (facts : Facts M) {n : ℕ} {u t : M.R} (e : G.edge (f.returns n) u t) :
    ∃ i a j b l H J, f.Source n u i a j ∧ InHeight R (R.pair a j) b ∧ f.Points i b l a ∧
      (∀ y, G.edge f.residual t y ↔ y = G.numeral ((readings path).level J)) ∧
      let v := readings path
      let r := addr R (program pr_relative R (R.pair (R.pair a j) b)) l
      v.height i (addr R a j) = H ∧ v.label (G.pack H r) = v.host (addr R a j) ∧
        v.down (G.pack H r) = J ∧ v.level H = grade G n := by
  obtain ⟨i,a,j,b,l,h,s,p,d,rfl⟩ := (f.returns_iff _ _ _).mp e
  obtain ⟨k,H,c,g⟩ := h.2
  obtain ⟨q,J,r,v⟩ := p
  obtain ⟨w,z,y⟩ := f.returned facts c s r v
  exact ⟨i,a,j,b,l,H,J,h,s,⟨q,J,r,v⟩,f.residualAt r d,w,z,y,g⟩

theorem aligned (facts : Facts M) (T : Rows G) (n : ℕ) :
    (readings path).Aligned T (f.returns n) f.residual (grade G n) := by
  intro u t y _ e g
  obtain ⟨i,a,j,b,l,H,J,_,_,_,eq,w,z,r,h⟩ := f.recover facts e
  have val := G.numeral_inj ((eq _).mp g)
  refine ⟨i,addr R a j,addr R (program pr_relative R (R.pair (R.pair a j) b)) l,?_⟩
  dsimp only
  rw [w,r,val]
  exact ⟨z,h,rfl⟩

theorem strict (facts : Facts M) {T : Rows G} {n : ℕ} {u t : M.R} {y : M.N}
    (a : T.Offer u) (e : G.edge (f.returns n) u t) (g : G.edge f.residual t (G.numeral y)) :
    M.pred lessIndex y (grade G n) :=
  (readings path).strict (falls path facts) (f.aligned facts T n) a e g

/-- A direct comparison for a registered chain, with no ambient colour table,
no offered grade, and no numerical parent equality as an assumption. -/
theorem strictRecord (facts : Facts M) (t : Record f.p) {i j k H l q J : M.N}
    (lt : i < t.last) (h : InHeight R (R.pair (t.addr i) j) (t.addr (R.M.S i)))
    (src : f.At t.time (t.addr i) j k H) (dst : f.At t.time t.tip l (R.S q) J)
    (res : program pr_resolve R (R.pair t.tip q) = R.S (t.addr i)) :
    M.pred lessIndex ((readings path).level J) ((readings path).level H) := by
  have v := t.range facts ((R.M.next _ _).mpr lt) h
  obtain ⟨u,e,r⟩ := f.returned facts src v dst res
  have z := falls path facts t.time (addr R (t.addr i) j)
    (addr R (program pr_relative R (R.pair (R.pair (t.addr i) j) t.tip)) l)
  dsimp only at z
  rw [u,r] at z
  exact z e

/-- Already supplied step indices and their graph can be kept verbatim. -/
def withIndices (w : M.N → M.N) (idx : M.R)
    (graph : ∀ i j, M.lower (G.pack i j) idx ↔ w i = j)
    (step : ∀ i, M.pred (indexOf moveCode) (G.pack (path.state i) (w i))
      (path.state (G.succ i))) : Frame path R where
  p := { f.p with
    indexAt := w
    indices := idx
    choices := graph
    checked := by rw [f.state]; exact step }
  state := f.state
  graph := f.graph

end Frame
end
end R5TRAlignment
