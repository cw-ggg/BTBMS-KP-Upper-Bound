import R5TRNestQuery
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 3000
namespace R5TRNest
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRRegistration
open Primrec (fst snd const)
open R4Validity (enc)
open TBMS.Native (Expr)
noncomputable section
open BTBMS BTBMS.Scan
open R5TRPropagate (zeros)

theorem jump_eq {E : Forest} {a : Addr} {n q : ℕ}
    (h : resp E (actualKeys E) (address a) (query n) = some q) :
    jump (enc E) n a = resolve a q := by
  unfold resp actualKeys at h
  unfold jump residual
  rw [column_enc]
  cases e : E.colAt (address a) with
  | none => simp [e] at h
  | some l =>
    have w := cursor_query (number a) n l
    unfold key number at w
    rw [e,Option.getD_some,w,Option.map_eq_some_iff] at h
    obtain ⟨⟨p,F⟩,g,rfl⟩ := h
    rw [Option.map_some,Option.bind_some,R4Validity.entries, List.getElem?_map]
    rw [R4Validity.entries] at g
    rw [g]; rfl

theorem path_walk {E : Forest} (v : InL E) {t a b : Addr} {n p q : ℕ}
    (e : Scan.Path E (actualKeys E) (address t) (query n) p q)
    (h : resolve t p = some a) (g : resolve t q = some b) :
    ∃ r, walk (enc E) n a r = some b := by
  induction e generalizing b with
  | refl => rw [h] at g; cases g; exact ⟨0,rfl⟩
  | @tail i j e z ih =>
    have l := edge_lt v.1 z
    obtain ⟨o,e',d⟩ := z
    have z : resolve t i = some (tuple o) := congrArg (Option.map tuple) e'
    obtain ⟨r,u⟩ := ih z
    refine ⟨r+1,?_⟩
    rw [walk,Function.iterate_succ_apply',←walk,u]
    change jump (enc E) n (tuple o) = _
    rw [jump_eq (a:=tuple o) d]
    exact res.mpr ((ColAddr.resolve_of_resolve_lt e' l).trans (res.mp g))
