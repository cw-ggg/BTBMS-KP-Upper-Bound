import R5TRTerminalCut

/-! Full fibres on the preselection carrier, indexed by the frozen name of the residual parent. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TRTerminal
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment
open R5WCode Encodable Denumerable
open TBMS.Native (Entry Column)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section

open R5TRAlignment.Frame
variable {M : Model} {m : ℕ} {G : Ground M} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R)

variable {X : Type} {Γ : Ctx M X} {i a j k H : X → M.N}

theorem headLow (g : M.N) (u : Local.Num Γ i) (v : Local.Num Γ a) (w : Local.Num Γ j)
    (p : Local.Num Γ k) (h : Local.Num Γ H) :
    Simple Γ (fun z => Head f g (i z) (a z) (j z) (k z) (H z)) := by
  unfold Head ColumnAt pos
  rw [←f.p.pack,←f.p.succ]
  refine exN ?_
  intro _ _ _ r c d
  have C := num d
  have entries := appLow (R:=R) (program_pr pr_entries) C
  have tail := appLow (R:=R) (program_pr pr_drop) ((w.comp r).pair G entries)
  exact ((appLow (R:=R) (program_pr pr_column) ((f.stateLow (u.comp r)).pair G (v.comp r))).eq
    (C.next G)).and (((appLow (R:=R) (program_pr pr_cursor) (C.pair G (Local.Num.const g))).eq
      (w.comp r)).and ((appLow (R:=R) (program_pr pr_first) tail).eq
        (((p.comp r).pair G (h.comp r)).next G)))

/-- The carrier uses mother codes. A frozen edge reads the sign at a particular
ancestor address of this same record. No good-part or selection filter is applied. -/
structure Register (M : Model) where
  carrier : M.F
  frozen : M.F
  comparison : M.F

def Fibre (g : M.N) (B : Register M) (α t : M.R) := ∃ i a j b d,
  t = mother G i a d ∧ M.upper t B.carrier ∧
  G.edge B.frozen t (G.pair (G.numeral b) α) ∧
  f.Points i a j b ∧ ∃ k H, Head f g i a j k H

theorem fibreLow (g : M.N) (B : Register M) : Binary (M:=M) (Fibre f g B) := by
  intro X Γ α t r s
  refine exN ?_
  intro _ _ _ l _ e
  refine exN ?_
  intro _ _ _ p _ y
  refine exN ?_
  intro _ _ _ q _ z
  refine exN ?_
  intro _ _ _ u _ c
  refine exR ?_
  intro _ _ _ v _ d
  have ij := u.trans v
  have ia := q.trans ij
  have ii := p.trans ia
  have il := l.trans ii
  have I := num (ii.num e)
  have A := num (ia.num y)
  have J := num (ij.num z)
  have T := real (il.real s)
  have C := num (v.num c)
  refine (T.eq (((I.pair G A).numeral G).pair G (real d))).and ((T.elem (Term.const _)).and
    ((T.edge G ((C.numeral G).pair G (real (il.real r))) (Term.const _)).and
      ((f.pointsLow I A J C).and (exN ?_))))
  intro _ _ _ h _ k
  refine exN ?_
  intro _ _ _ b _ H
  have m' := h.trans b
  exact headLow f g (I.comp m') (A.comp m') (J.comp m') (num (b.num k)) (num H)

def fibres (g : M.N) (B : Register M) : Pools G :=
  ⟨(binary_family G (fibreLow f g B)).choose,B.comparison⟩

theorem member (g : M.N) (B : Register M) (α t : M.R) :
    ((fibres f g B).row α).has t ↔ Fibre f g B α t :=
  (binary_family G (fibreLow f g B)).choose_spec _ _

theorem real_parent (facts : Facts M) {g i a j k H : M.N} (h : Head f g i a j k H) :
    ∃ b c, f.Points i a j b ∧ ColumnAt f i b c ∧
      program pr_number R b < program pr_number R a ∧ k = R.S (program pr_number R b) := by
  have v := (head_spec f facts h).1
  obtain ⟨q,b,c,e,r,u,l,t⟩ := parent R facts (f.p.valid i) v
  rw [e] at v
  exact ⟨b,c,⟨q,H,v,r⟩,t,l,by rw [u,e]⟩

theorem survives (facts : Facts M) {g : M.N} {B : Register M} {α t : M.R}
    (h : ((fibres f g B).row α).has t) : ∃ j, f.Survives g (G.pair t (G.numeral j)) := by
  obtain ⟨i,a,j,_,d,rfl,_,_,_,k,H,v⟩ := (member f _ _ _ _).mp h
  obtain ⟨p,r,_⟩ := head_spec f facts v
  exact ⟨j,i,a,j,d,k,H,rfl,p,r⟩

def lastGrade (G : Ground M) (m : ℕ) := OmegaY.PTO.Sentence.num G.ar.raw m

theorem noParent (facts : Facts M) (hm : 2 ≤ m) (B : Register M) (α t : M.R) :
    ¬((fibres f (lastGrade G m) B).row α).has t := by
  intro h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,c,e,rfl,r⟩ := (member f _ _ _ _).mp h
  unfold lastGrade at r
  rw [exhausted f facts hm e,drop_read facts,end_read facts,←f.p.zero,←f.p.succ] at r
  exact G.ar.succ_ne _ r.symm

end
end R5TRTerminal
