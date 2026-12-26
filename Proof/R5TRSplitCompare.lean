import R5TRSplitBoundary
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace R5TRSplit
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)

section
variable {N : Type} [LinearOrder N] [Zero N] {P : ℕ → N → N → Prop} (B : RawModel P)

abbrev count (a H : N) := total B (owner B a) H
abbrev leftEnd (a H i : N) := startAt B (owner B a) H i
abbrev rightEnd (a H i : N) := leftEnd B a H (B.S i)
abbrev piece (a H i : N) := part B H (leftEnd B a H i) (rightEnd B a H i)
abbrev beginAt (a H i : N) := offset B H (leftEnd B a H i)
abbrev finishAt (a H i : N) := offset B H (rightEnd B a H i)

def Aligned (a H b J i : N) := leftEnd B a H i = leftEnd B b J i ∧
    beginAt B a H i = beginAt B b J i

/-- Purely numerical positions of a first discrepancy at token m. -/
def Geometry (a H b J m i : N) :=
  (∀ j, j < i → j < count B a H ∧ j < count B b J ∧ Aligned B a H b J j ∧
    len B (piece B a H j) = len B (piece B b J j) ∧ finishAt B a H j ≤ m) ∧
  i < count B b J ∧ (count B a H ≤ i ∨
    (i < count B a H ∧ Aligned B a H b J i ∧
      ((∃ k, k < len B (piece B a H i) ∧ k < len B (piece B b J i) ∧
         m = add B (beginAt B a H i) k) ∨
       (finishAt B a H i ≤ m ∧ len B (piece B a H i) ≤ len B (piece B b J i) ∧
        ∃ k, k < width B (piece B b J i) ∧ len B (piece B a H i) = offset B (piece B b J i) k))))
end

variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {q tok x y p t v z : M.R} {n : ℕ} {i a H b J j : M.N}

theorem bounds (facts : Facts M) (g : i < count R a H) :
    root R a H i ≤ root R a H (R.S i) ∧ root R a H (R.S i) ≤ width R H := by
  have u : i < R.S i := by rw [R.s]; exact R.M.lt_next _
  refine ⟨(((laws R facts _ _ _ _).1 g).2.2 u).le,?_⟩
  have l := laws R facts (owner R a) H (R.S i) i
  by_cases h : R.S i < count R a H
  · exact (l.1 h).1.le
  exact (l.2.1 h).le

include f in
theorem transferFirst (facts : Facts M)
    (sx : D.Whole R p a H x) (sz : D.Whole R t b J z)
    (vx : Row R D p a H v) (vz : Row R D t b J y)
    (d : Words.wins G D.alphabet x z j) (g : Geometry R a H b J j i) :
    Words.same G v y i ∧ ∃ w, G.col y i = embed G w ∧
      (G.col v i = stop G ∨ ∃ u, G.col v i = embed G u ∧ ∃ k, Words.wins G (colors D) u w k) := by
  have earlier {k} (h : k ≤ j) : Words.same G x z k := by
    intro l e
    rw [R.less] at e
    exact d.1 l (by rw [R.less]; exact e.trans_le h)
  constructor
  · intro l e
    rw [R.less] at e
    obtain ⟨u,w,⟨same,eq⟩,size,h⟩ := g.1 _ e
    obtain ⟨_,r,rk,er⟩ := (vx l).resolve_right (fun z => z.1 u)
    obtain ⟨_,s,sk,es⟩ := (vz l).resolve_right (fun z => z.1 w)
    obtain ⟨ll,le⟩ := bounds facts u
    obtain ⟨rl,re⟩ := bounds facts w
    change root R a H l = root R b J l at same
    unfold piece leftEnd rightEnd at size
    change offset R H (root R a H l) = offset R J (root R b J l) at eq
    change len R (part R H (root R a H l) _) = len R (part R J (root R b J l) _) at size
    rw [←same] at rl eq sk size
    have k := equalPiece f facts ll le rl re eq sx rk sz sk size (earlier h)
    rw [←er,←es,k]
  obtain ⟨_,w,sw,ew⟩ := (vz i).resolve_right (fun z => z.1 g.2.1)
  refine ⟨w,ew.symm,?_⟩
  rcases g.2.2 with e|⟨l,⟨same,eq⟩,k⟩
  · exact .inl ((vx i).resolve_left (fun z => (not_lt.mpr e) z.1)).2.symm
  obtain ⟨_,u,su,eu⟩ := (vx i).resolve_right (fun z => z.1 l)
  obtain ⟨ll,le⟩ := bounds facts l
  obtain ⟨rl,re⟩ := bounds facts g.2.1
  change root R a H i = root R b J i at same
  change offset R H (root R a H i) = offset R J (root R b J i) at eq
  rw [←same] at rl eq sw
  refine .inr ⟨u,eu.symm,?_⟩
  have eqp : piece R b J i = part R J (root R a H i) (root R b J (R.S i)) := by
    rw [same]
  rcases k with ⟨k,lg,rg,rfl⟩|⟨h,lim,k,lt,cut⟩
  · rw [eqp] at rg
    exact ⟨k,insideFirst f facts ll le rl re eq sx su sz sw lg rg d⟩
  rw [eqp] at lim lt cut
  exact ⟨_,prefixFirst f facts ll le rl re eq sx su sz sw lt cut lim (earlier h)⟩
end
end R5TRSplit
