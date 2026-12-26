import R5TRRankModel
import R5TRTrackRegister
import R5TRClockNative

/-! The same path, read with the four fixed rank programs. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TRAlignment
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRClock
open TBMS.Native (Expr Entry)
open R5WCode Encodable Denumerable
noncomputable section

variable {M : Model} {m : ℕ} {G : Ground M} (path : R5TRClock.Path m G)

def readings : Readings G := ⟨path.state, R5TRRank.down.get G.ar.raw, R5TRRank.level.get G.ar.raw,
    R5TRRank.label.get G.ar.raw, R5TRRank.host.get G.ar.raw⟩

theorem bound (facts : Facts M) (i : M.N) : R5TRRank.Bound m G.ar.raw (path.state i) :=
  (R5TRRank.all_times facts G _ _ path.reads path.initial path.moves i).2

theorem cap (facts : Facts M) : Cap m (readings path) :=
  fun i a => (bound path facts i a G.zero).1

theorem falls (facts : Facts M) : (readings path).Falls :=
  (readings path).fromGrades m fun i => R5TRRank.finite (bound path facts i)

/-- Witness-preserving form of `R5TRTrack.read`. -/
theorem track (facts : Facts M) :
    ∃ (_ : LinearOrder M.N) (_ : Zero M.N) (B : RawModel M.pred) (p : R5TRTrack.Path B m G),
      p.stateAt = path.state ∧ p.graph = path.graph := by
  let f := path.state
  let u := path.graph
  have g := path.reads
  have sf := path.initial
  have t := path.moves
  letI := M.num
  let A := G.ar
  have mem : Reals M (setOfReal M u) := ⟨u,rfl⟩
  obtain ⟨ord,z,B,sets⟩ := RawModel.of_raw A.raw A.linear A.zero A.succ A.pred (A.model.ti_with mem)
  obtain ⟨e₀,e₁,e₂⟩ := History.raw_agree A.raw B.toRaw
  have fn : Geo.Fn B.M f := by
    have ad : Geo.Ad B.M (setOfReal M u) := by rw [Geo.Ad,sets]; exact Definable.predicate _ _
    apply B.M.graph
    intro x y hx hy
    apply (ad.subst (Geo.Fn.pair hx hy)).of_eq
    intro i
    rw [←B.p,←e₂]
    exact g _ _
  let rel (i n : M.N) := M.pred (indexOf moveCode) (B.pair (f i) n) (f (B.M.S i))
  have rel_ad : Geo.Bin B.M rel := by
    intro i n hi hn
    apply (B.relation (indexOf moveCode) ((fn.comp hi).pair hn) (fn.comp hi.succ)).of_eq
    intro k
    rw [←B.p]
  obtain ⟨w,hw,h⟩ := B.M.pick rel_ad (by
    intro i
    unfold rel
    rw [←e₂,←B.s,←e₁]
    exact t i)
  have good := (hw.comp B.M.left_fn).eq B.M.right_fn
  rw [Geo.Ad,sets] at good
  obtain ⟨v,b⟩ := A.model.closed mem good
  have numEq (k) : OmegaY.PTO.Sentence.num A.raw k = OmegaY.PTO.Sentence.num B.toRaw k := by
    induction k with
    | zero => exact e₀
    | succ k ih => rw [OmegaY.PTO.Sentence.num,OmegaY.PTO.Sentence.num,ih,e₁]
  have init : f 0 = OmegaY.PTO.Sentence.num B.toRaw (start m) := by rw [←B.z,←e₀,←numEq]; exact sf
  have all : ∀ i, Valid B (f i) := B.M.ind ((valid_ad B).subst fn)
    (init.symm ▸ start_valid B facts m) (fun i ih => (forward B facts ih (h i)).1)
  refine ⟨ord,z,B,⟨f,w,u,v,g,?_,sf,?_,e₂,e₀,e₁,all,?_⟩,rfl,rfl⟩
  · intro i n
    change setOfReal M v (A.raw.pair i n) ↔ _
    simp only [b,e₂,B.p,B.M.fst,B.M.snd]
  · intro i
    unfold Local.Ground.pack Local.Ground.succ
    rw [show G.ar.raw.pair = B.pair from e₂,show G.ar.raw.S = B.S from e₁,B.s]
    exact h i
  · intro i
    unfold Local.Ground.succ
    rw [show G.ar.raw.S = B.S from e₁,B.s]
    exact (forward B facts (all i) (h i)).2

/-! `Slot` is ((path,column),index). The rank address is (path,(column,index)). -/

def regroup (s : Slot) : R5TRRank.Addr := (s.1.1,s.1.2,s.2)

def nest (s : Slot) (b : Addr) : Addr := (s.1.1 ++ (s.1.2,s.2) :: b.1,b.2)

open Primrec in
theorem pr_nest : Primrec (fun z : Slot × Addr => nest z.1 z.2) :=
  (Primrec.list_append.comp (fst.comp (fst.comp fst)) (Primrec.list_cons.comp
    ((snd.comp (fst.comp fst)).pair (snd.comp fst)) (fst.comp snd))).pair (snd.comp snd)

theorem locate_slot {x : Expr} {s : Slot} {e : Entry} (h : slot x s = some e) :
    R5TRRank.locate x (regroup s) = e := by
  obtain ⟨⟨l,c⟩,j⟩ := s
  induction l generalizing x with
  | nil => exact congrArg (fun o : Option Entry => o.getD R5TRRank.dummy) h
  | cons a l ih =>
    change R5TRRank.locate (R5TRRank.slot x a).2 (regroup ((l,c),j)) = _
    have aux : inside x (a :: l) = (lookup x a).bind (fun u => inside u.2 l) := by
      simp only [inside,List.foldl_cons,Option.bind_some]
      cases lookup x a with
      | some => rfl
      | none =>
        clear h ih
        induction l <;> simp_all
    simp only [slot,column,aux] at h
    change R5TRRank.locate ((lookup x a).getD R5TRRank.dummy).2 _ = _
    cases g : lookup x a with
    | none => simp [g] at h
    | some v => rw [g] at h; exact ih h

theorem nested_slot {x : Expr} {s : Slot} {e : Entry} (h : slot x s = some e)
    (b : Addr) (j : ℕ) : slot x (nest s b,j) = slot e.2 (b,j) := by
  have hit : (inside x s.1.1).bind (fun y => lookup y (s.1.2,s.2)) = some e := by
    simpa only [slot,column,lookup,Option.bind_assoc] using h
  have sub : inside x (nest s b).1 = inside e.2 b.1 := by
    simp only [inside,nest,List.foldl_append,List.foldl_cons]
    unfold inside at hit
    generalize List.foldl _ _ _ = u at hit ⊢
    cases u with
    | none => contradiction
    | some y =>
      simp only [Option.bind_some] at hit ⊢
      rw [hit]; rfl
  simp only [slot,column,sub]; rfl

theorem resolved (a b : Addr) (q : ℕ) (h : resolve b q = some a) : number a = q := by
  obtain ⟨d,hd,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ((BTBMS.ColAddr.resolve_spec _ _ _ _).mp hd).2

theorem unpair {α β : Type} [Denumerable α] [Denumerable β] (n : ℕ) :
    ofNat (α × β) n = (ofNat α (U.left n),ofNat β (U.right n)) := by
  rw [←prod_std,←pair_std,U.pair_unpair]

section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (B : RawModel W)

def addr (a j : N) := B.pair (B.left a) (B.pair (B.right a) j)
def under (a j b : N) := program pr_nest B (B.pair (B.pair a j) b)
def cell (x a j k H : N) := program pr_slot B (B.pair x (B.pair a j)) = B.S (B.pair k H)
end

variable [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}

theorem hostNumber (facts : Facts M) (a j : M.N) :
    R5TRRank.host.get R.toRaw (addr R a j) = R.S (program pr_number R a) := by
  let v := Raw.PR.id.left
  have law := (R5TRRank.host.pr.comp (v.left.pair (v.right.pair Raw.PR.id.right))).eq
    (((program_pr pr_number).comp v).succ)
  have t := transfer facts R law (by
    intro z
    simp only [R5TRRank.Reader.exact, R5TRRank.number]
    track_std
    rw [unpair (α:=R5TRTrack.Route) (β:=ℕ) (U.left z),ofNat_nat,encode_nat]
    rfl) (R.pair a j)
  simp only [R.left_pair,R.right_pair] at t
  exact t

theorem readCell (facts : Facts M) {x a j k H : M.N} (h : cell R x a j k H) :
    R5TRRank.label.get R.toRaw (R.pair x (addr R a j)) = k ∧
    R5TRRank.down.get R.toRaw (R.pair x (addr R a j)) = H := by
  let x₀ := Raw.PR.id.left.left
  let a₀ := Raw.PR.id.left.right.left
  let j₀ := Raw.PR.id.left.right.right
  let d := Raw.PR.id.right
  have s := x₀.pair (a₀.left.pair (a₀.right.pair j₀))
  have law := (((program_pr pr_slot).comp Raw.PR.id.left).eq d.succ).imp
    (((R5TRRank.label.pr.comp s).eq d.left).and ((R5TRRank.down.pr.comp s).eq d.right))
  have t := transfer facts R law (by
    intro z
    simp only [R5TRRank.Reader.exact,R5TRRank.parent,R5TRRank.child,R5TRRank.readCell]
    track_std
    simp only [Nat.unpair_pair,prod_std,ofNat_nat,some_iff]
    intro he
    rw [unpair (α:=Expr) (β:=Slot),unpair (α:=Addr) (β:=ℕ),
      unpair (α:=R5TRTrack.Route) (β:=ℕ),ofNat_nat,ofNat_nat,
      unpair (α:=ℕ) (β:=Expr),ofNat_nat] at he
    have eq := locate_slot he
    simp only [regroup] at eq
    rw [eq,encode_ofNat]; exact ⟨rfl,rfl⟩) (R.pair (R.pair x (R.pair a j)) (R.pair k H))
  simp only [R.left_pair,R.right_pair] at t
  exact t h

theorem underCell (facts : Facts M) {x a j k H : M.N} (h : cell R x a j k H)
    (b l : M.N) : program pr_slot R (R.pair x (R.pair (under R a j b) l)) =
      program pr_slot R (R.pair H (R.pair b l)) := by
  let v := Raw.PR.id.left.left
  let d := Raw.PR.id.left.right
  let r := Raw.PR.id.right
  have c := (program_pr pr_nest).comp (v.right.pair r.left)
  have law := (((program_pr pr_slot).comp v).eq d.succ).imp
    (((program_pr pr_slot).comp (v.left.pair (c.pair r.right))).eq
     ((program_pr pr_slot).comp (d.right.pair (r.left.pair r.right))))
  have t := transfer facts R law (by
    intro z
    track_std
    simp only [some_iff]
    intro he
    rw [unpair (α:=Expr) (β:=Slot),unpair (α:=ℕ) (β:=Expr)] at he
    rw [nested_slot he]) (R.pair (R.pair (R.pair x (R.pair a j)) (R.pair k H)) (R.pair b l))
  simp only [R.left_pair,R.right_pair] at t
  exact t h

theorem resolveNumber (facts : Facts M) {a b q : M.N}
    (h : program pr_resolve R (R.pair b q) = R.S a) : program pr_number R a = q := by
  have v := Raw.PR.id.left
  have law := (((program_pr pr_resolve).comp v).eq Raw.PR.id.right.succ).imp
    (((program_pr pr_number).comp Raw.PR.id.right).eq v.right)
  have t := transfer facts R law (by
    intro z
    track_std
    rw [some_iff,unpair (α:=Addr) (β:=ℕ),ofNat_nat,encode_nat]
    exact resolved _ _ _) (R.pair (R.pair b q) a)
  simp only [R.left_pair,R.right_pair] at t
  exact t h
end
end R5TRAlignment
