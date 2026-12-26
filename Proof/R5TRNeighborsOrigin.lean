import R5TRNeighbors
import R5TRPriceOrder
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRNeighbors
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

variable {f} {A tag : M.R} {L U : M.N}

/-- Recover the original write of the next link, including a free first link. -/
theorem original (chart : Chart G (axis W) (Update f) F) (mem : (axis W).has tag)
    (e : G.edge F tag (mother G s (R.M.atIndex U L) (data G L U A))) (lt : i < L) :
    ∃ C V, Prefix R G (R.M.S i) U C A V ∧ (axis W).has (G.col A i) ∧
      G.edge F (G.col A i) (mother G s (R.M.atIndex U (R.M.S i)) (data G (R.M.S i) C V)) := by
  obtain ⟨T,d⟩ := unary_family G.low (sharesLow f F s (R.M.S i) U A)
  have start : M.upper tag T := (d _).mpr ⟨L,U,A,(R.M.next _ _).mpr lt,
    ⟨fun _ _ => rfl,fun _ _ => rfl⟩,e⟩
  obtain ⟨γ,hγ,z,minimal⟩ := (axisPaid W).wf T ⟨tag,mem,start⟩
  obtain ⟨K,C,V,k,p,g⟩ := (d _).mp z
  obtain ⟨_,_,⟨_,j,E,B,_,_,rfl,he,pre,t,_,_⟩,old⟩ := (chartAt chart hγ).mp g
  obtain ⟨rfl,_,de⟩ := motherInj he
  obtain ⟨rfl,rfl,rfl⟩ := dataInj de
  have ij := R.M.lt_next_iff.mp ((R.M.next _ _).mp k)
  have je : i = j := by
    rcases ij.eq_or_lt with h|h
    · exact h
    rcases old with ⟨⟨_,_,_,_,b⟩,_⟩|⟨β,y,hβ,b⟩
    · have a := (dataInj (motherInj b).2.2).1
      have zero : G.zero = (0 : M.N) := f.p.zero.trans R.z
      exact (not_lt.mpr (R.M.zero i) (a.trans zero ▸ h)).elim
    have m := (R.M.next _ _).mpr h
    exact (minimal β hβ b ((d β).mpr ⟨j,E,B,m,⟨fun n q => (p.1 n q).trans
      (pre.1 n (q.trans m)).symm,fun n q => (p.2 n q).trans
      (pre.2 n (q.trans_le m)).symm⟩,y⟩)).elim
  subst j
  rw [p.2 i (R.M.lt_next i),t]
  exact ⟨C,V,⟨fun n u => (p.1 n u).symm, fun n u => (p.2 n u).symm⟩,hγ,by rw [p.1 _ le_rfl]; exact g⟩
end
end R5TRNeighbors
