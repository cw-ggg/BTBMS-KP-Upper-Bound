import R5TRExtraLogUpdate
import R5TRExtraOrderBase
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000
namespace R5TRExtraOrder
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRBooks R5TRAssembly
open R5TRSibling (AtName Chain dictionary readName)
open R5WCode
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {F F' : M.F} {W : Window G} {q tok p b d t y x : M.R} {i j k : M.N}
open OmegaY.PTO.Gap.SetTree (Term)

variable (c : Chart G (axis W) (R5TRExtraLog.Update f) F)
include c

theorem actual : Back W F f := by
  intro t y ht e
  obtain ⟨_,_,⟨s,n,D,B,U,A,rfl,rfl,pre,last,_⟩,prev⟩ := (R5TRExtraLog.chartAt c ht).mp e
  refine ⟨s,n,U,A,D,B,rfl,(R5TRExtraLog.unpack f ((R5TRExtraLog.table_iff f _).mpr
    (R5TRExtraLog.chartRegistered c ht e))).chain,pre,last,?_⟩
  rcases prev with ⟨⟨_,_,_,_,u⟩,_⟩|⟨b,h,hb,lt⟩
  · exact .inl ((dataInj (motherInj u).2.2).1.trans (f.p.zero.trans R.z))
  exact .inr ⟨b,⟨hb,h⟩,lt⟩

variable (o : Chart G (axis W) (Update f) F')
include o

/-- Induct over the signature axis, preserving the actual parent witness. -/
theorem retain : ∀ t, (axis W).has t → ∀ y, G.edge F' t y → G.edge F t y := by
  let P (t : M.R) := ∀ y, G.edge F' t y → G.edge F t y
  have l : Unary (M:=M) P := fun t => allR fun _ k _ y =>
    (G.edge_def (Term.const _) (k.real t) y).imp (G.edge_def (Term.const _) (k.real t) y)
  refine (axisPaid W).wf.simple G.low (l (realId M)) ?_
  intro t ht ih y e
  obtain ⟨_,reg,⟨s,n,D,B,U,A,rfl,rfl,pre,last,st,z⟩,prev⟩ := (chartAt o ht).mp e
  refine (R5TRExtraLog.chartAt c ht).mpr ⟨_,(R5TRExtraLog.table_iff f _).mpr
    ⟨s,n,D,B,R5TRExtraLog.ofOld (unpack f reg),rfl⟩,⟨s,n,D,B,U,A,rfl,rfl,pre,last,st,?_⟩,?_⟩
  · rcases z with v|⟨α,h,g⟩
    · exact .inl v
    exact .inr ⟨α,h,.inl g⟩
  rcases prev with r|⟨b,w,hb,lt⟩
  · exact .inl r
  exact .inr ⟨b,ih b hb lt _ w,hb,lt⟩

theorem keepWritten (h : Written G (axis W) F' p) : Written G (axis W) F p := by
  obtain ⟨b,u,l⟩ := h
  exact ⟨b,u,retain c o b u _ l⟩

theorem keepToken (h : G.edge (tokens W F') q tok) : G.edge (tokens W F) q tok := by
  have v (i) : Written G (axis W) F' (Rows.mother G (G.col q i)) := by
    obtain ⟨u,⟨a,b⟩,_⟩ := ((tokenAt W F' _ _).mp h).1 i
    exact ⟨u,a,b⟩
  exact ((original o).tokenIff (actual c) v (fun i => keepWritten c o (v i))).mp h

/-- For an ordinary request with a token on the original chart the entire
row coincides. No equality of selected subfamilies is used. -/
theorem ordinaryRow {T : Rows G} (r : Presentation T q) (h : G.edge (tokens W F') q tok) (y : M.R) :
    G.edge F (stamp G (G.pair q tok)) y ↔ G.edge F' (stamp G (G.pair q tok)) y := by
  refine ⟨fun e => ?_,retain c o _ (stamped W _) _⟩
  obtain ⟨_,_,⟨s,n,D,B,U,A,rfl,rfl,pre,last,st,z⟩,_⟩ :=
    (R5TRExtraLog.chartAt c (stamped W _)).mp e
  have a := (R5TRExtraLog.ordinary f r).mp (R5TRExtraLog.dispatchOfStamp f z)
  obtain ⟨_,_,l,j,x,k,H,w,m,_⟩ := a
  obtain ⟨rfl,rfl⟩ := G.pair_eq w
  obtain ⟨b,⟨hb,u⟩,lt⟩ := ((tokenAt W F' _ _).mp h).1 l
  rw [m,Rows.mother,(R5TRBooks.sides G _ _).2,aliasMother] at u
  exact (chartAt o (stamped W _)).mpr ⟨_,(table_iff f _).mpr (chartRegistered o hb u),
    ⟨s,n,D,B,U,A,rfl,rfl,pre,last,st,.inr ⟨_,rfl,
      (R5TRExtraLog.ordinary f r).mp (R5TRExtraLog.dispatchOfStamp f z)⟩⟩,.inr ⟨b,u,hb,lt⟩⟩
end
end R5TRExtraOrder
