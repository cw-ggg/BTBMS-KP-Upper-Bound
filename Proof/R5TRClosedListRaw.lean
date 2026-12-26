import R5TRClosedListRows
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000
namespace R5TRClosedList
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic GapStudy.ThreeSort.Local
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRAlignment.Frame R5TRRegistration R5TRClock
open R5TRSplit (startAt total part)
open R5TRLastWord (trunk)
open R5UpperKernel (weakIndex weak_test)
open R4Validity (enc)
open TBMS.Native (Expr ExprLt)
open OmegaY.PTO.Gap.SetTree (Term)
noncomputable section
variable {M : Model} {G : Ground M} {X : Type} {Γ : Ctx M X}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G}
  (f : Frame path R)
open R5TRClosed (shape key pr_norm pool compareAt record firstPool)
open R5TRSplit (count owner leftEnd rightEnd piece readCol parentAt)
open R5TRTerminal (Body Children selected)
open R5TRAssembly (Start)

abbrev rawLetter (s a i : M.N) := G.numeral (raw R (f.p.stateAt s) a i)

theorem rawLow : Low M (rawLetter f) := by
  intro _ _ _ _ _ s a i
  have p := appLow (R:=R) (program_pr pr_number) a
  have h := R5TRClosedKeys.trunkLow f s a
  have v := (p.next G).pair G h
  have l := appLow (R:=R) (program_pr R5TRSplit.pr_place) (v.pair G i)
  have r := appLow (R:=R) (program_pr R5TRSplit.pr_place) (v.pair G (i.next G))
  unfold rawLetter raw piece part rightEnd leftEnd startAt owner
  rw [←f.p.pack,←f.p.succ]
  exact (appLow (R:=R) (program_pr pr_norm) (p.pair G
    (appLow (R:=R) (program_pr R5TRSplit.pr_portion) (h.pair G (l.pair G r))))).numeral G

abbrev rawRows := rows f (rawLetter f) (rawLow f)
abbrev rawAxis : Axis M := ⟨fun x => ∃ k, x = G.numeral k,G.edge (nativeCmp f)⟩

theorem rawTotal (s a : M.N) : ∃! u, G.edge (rawRows f) (record G s a) u :=
  total f _ (rawLow f) s a

variable {f} {s t a b : M.N} {u v : M.R}

/-- Unconditional comparison on the physical child list, before changing
    origins. The conclusion is a first difference, with no weak-order claim. -/
theorem rawStrict (facts : Facts M) (h : Closed f s a) (k : Closed f t b)
    (p : (pool f).lt (record G s a) (record G t b))
    (r : G.edge (rawRows f) (record G s a) u) (w : G.edge (rawRows f) (record G t b) v) :
    ∃ i, Difference R a (trunk R (f.p.stateAt s) a) b (trunk R (f.p.stateAt t) b) i ∧
      Words.wins G (sum G (point G) (rawAxis f)) u v i := by
  have l := (rowAt f _ (rawLow f) s a u).mp r
  have m := (rowAt f _ (rawLow f) t b v).mp w
  obtain ⟨i,z⟩ := firstDiff facts h k p
  refine ⟨i,z,?_,?_⟩
  · intro j g
    rw [R.less] at g
    obtain ⟨x,y,_,e⟩ := z.1 j g
    have eq : rawLetter f s a j = rawLetter f t b j := congrArg G.numeral e
    rw [l,m,field,field,if_pos x,if_pos y,eq]
  rw [l,m,field,field,if_pos z.2.1]
  rcases z.2.2.2 with e|⟨x,t⟩
  · rw [if_neg (lt_irrefl _ ∘ fun g => e ▸ g)]
    exact .inl ⟨⟨_,rfl,rfl⟩,.inl ⟨_,⟨_,rfl⟩,rfl⟩⟩
  rw [if_pos x]
  exact .inr ⟨⟨_,⟨_,rfl⟩,rfl⟩,⟨_,⟨_,rfl⟩,rfl⟩,_,_,(nativeAt f _ _).mpr t,rfl,rfl⟩
end
end R5TRClosedList
