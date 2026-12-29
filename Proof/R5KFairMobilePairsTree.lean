import R5KFairMobilePairsSource
set_option autoImplicit false
noncomputable section
namespace R5KFairMobilePairs
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

open R5KFairOrdinal (Used)
open R5KLowerRestart.FairRun (graph)

variable {α : Type} {w : World} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {i L m : ℕ} {Γ : List (N α)} {σ : α → Obj} {a c : α} {F : Set Formula}

def reserve (L : ℕ) := L + 14

structure Result (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (i L : ℕ) (w : World)
    (p : Formula) (τ : ℕ → Obj) (u : ℕ → U) : Prop extends Core body o ρ Q i L w where
  paid : Pay w (bank L (reserve L))
  src : Source.Base p
  small : size p ≤ L
  avail : ∀ j, Avail w (τ j)
  neg : No body o ρ w (tr τ true p)
  trace : Trace body o ρ L (reserve L) w (tr τ true p)
  matched : Link (reserve L) w (tr id true p).params u τ
  badSource : Failure u p

def Found (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (i L : ℕ) (F : Set Formula)
    (T : Formula → Prop) := ∃ p ∈ F, T p ∧ ∃ w τ u, Result o ρ Q i L w p τ u

/- The logical clauses follow R5KFairCompile.run. The source clause now
checks the actual syntactic occurrence and keeps the valuation and number. -/
theorem walk (T : Formula → Prop) (d : Tree F a c Γ) (cut : d.cuts ≤ L)
    (z : State body o ρ Q i L w σ a c Γ)
    (paid : Pay w (bank L (reserve L+d.height+1))) (inside : ∀ p, Used p d → T p) :
    Found o ρ Q i L F T := by
  induction d generalizing w with
  | ident A =>
    have x := z.no _ List.mem_cons_self
    have y := z.no _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [N.map_dual] at y
    exact (conflict z.lose x y).elim
  | refl a => exact (noRefl z.lose paid (x := σ a) (B := body) (z.no _ List.mem_cons_self)).elim
  | @subst α _ _ x y a b d e s r left right =>
    have eq := equality (B := body) z.lose (z.ready x) (z.ready y) (z.no _ List.mem_cons_self)
    have same {a b : α} (h : Change x y a b) : σ a = σ b := by
      rcases h with rfl|⟨rfl,rfl⟩; rfl; exact eq
    have l := z.no _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have t := z.no _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [N.map,No,N.dual,Bool.not_not,same left,same right] at l t
    exact (conflict z.lose l t).elim
  | source p mem src inst =>
    obtain ⟨τ,rfl⟩ := inst
    have h := z.no _ List.mem_cons_self
    rw [tr_map] at h
    have d := z.cap _ List.mem_cons_self
    rw [depth_tr] at d
    have pay := paid.lower (show bank L (reserve L) ≤ _ by unfold bank; omega)
    have a (j) : Avail w ((σ ∘ τ) j) := z.ready _
    have b : size p < reserve L := by unfold reserve; omega
    obtain ⟨u,j,f⟩ := classify src z.lose pay d b (by unfold reserve; omega) a h
    refine ⟨p,mem,inside p rfl,w,_,u,z.toCore,pay,src,d,a,h,?_,j,f⟩
    have e : (tr id true p).map (σ ∘ τ) = tr (σ ∘ τ) true p := by rw [tr_map,comp_id]
    rw [← e] at h ⊢
    exact track _ z.lose pay d b a h
  | good =>
    have h := z.no _ List.mem_cons_self
    rw [tr_map,seed_map,z.small,z.large] at h
    have d := z.cap _ List.mem_cons_self
    rw [depth_tr] at d
    exact (good_closed z.toCore paid d (by unfold reserve; omega) h).elim
  | test t =>
    have h := z.no _ List.mem_cons_self
    rw [tr_map,Function.comp_update,seed_map,z.small,z.large,No,tr_dual] at h
    have d := z.cap _ List.mem_cons_self
    rw [depth_tr] at d
    exact (test_closed (z.ready t) z.toCore paid d (by unfold reserve; omega) h).elim
  | weak sub _ ih =>
    rw [Tree.height] at paid
    exact ih cut (z.sub sub) (paid.lower (by unfold bank; omega)) inside
  | both _ _ ih jh =>
    rw [Tree.height] at paid
    rw [Tree.cuts] at cut
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,_,s,e|e⟩ := splitAnd z.lose paid t (by simpa only [N.depth,N.depth_map] using d)
    · rw [N.depth] at d
      rw [N.map_map] at e
      exact ih (by omega) ((z.tail.move s).cons (by omega) e) (s.paid.lower (by unfold bank; omega)) (fun p e => inside p (.inl e))
    rw [N.depth] at d
    rw [N.map_map] at e
    exact jh (by omega) ((z.tail.move s).cons (by omega) e) (s.paid.lower (by unfold bank; omega)) (fun p e => inside p (.inr e))
  | left _ ih =>
    rw [Tree.height] at paid
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,_,s,e⟩ := useOr z.lose paid t (by simpa only [N.depth,N.depth_map] using d) (.inl rfl)
    rw [N.depth] at d
    rw [N.map_map] at e
    exact ih cut ((z.tail.move s).cons (by omega) e) (s.paid.lower (by unfold bank; omega)) inside
  | right _ ih =>
    rw [Tree.height] at paid
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,_,s,e⟩ := useOr z.lose paid t (by simpa only [N.depth,N.depth_map] using d) (.inr rfl)
    rw [N.depth] at d
    rw [N.map_map] at e
    exact ih cut ((z.tail.move s).cons (by omega) e) (s.paid.lower (by unfold bank; omega)) inside
  | ex x _ ih =>
    rw [Tree.height] at paid
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,_,s,e⟩ := useEx z.lose paid t (by simpa only [N.depth,N.depth_map] using d) (z.ready x)
    rw [N.depth] at d
    rw [← map_inst,N.map_map] at e
    exact ih cut ((z.tail.move s).cons (by rw [N.inst,N.depth_map]; omega) e)
      (s.paid.lower (by unfold bank; omega)) inside
  | all _ ih =>
    rw [Tree.height] at paid
    have d := z.cap _ List.mem_cons_self
    have t := z.no _ List.mem_cons_self
    rw [N.map] at t
    obtain ⟨_,_,s,u,m,e⟩ := splitForall z.lose paid t (by simpa only [N.depth,N.depth_map] using d)
    rw [N.depth] at d
    rw [N.map_map,Option.map_comp_map,← extend_inst] at e
    exact ih cut (((z.tail.move s).eigen u m).cons (by omega) e)
      (s.paid.lower (by unfold bank; omega)) inside
  | @cut _ _ _ _ A _ _ ih jh =>
    rw [Tree.height] at paid
    rw [Tree.cuts] at cut
    obtain ⟨_,_,s,e|e⟩ := decideN body z.lose paid (A := A.map σ) (by rw [N.depth_map]; omega)
    · rw [N.map_map] at e
      apply jh (by omega) ((z.move s).cons (by rw [N.depth_dual]; omega) ?_)
        (s.paid.lower (by unfold bank; omega)) (fun p e => inside p (.inr e))
      rwa [No,N.map_dual,N.dual_dual]
    rw [N.map_map] at e
    exact ih (by omega) ((z.move s).cons (by omega) e) (s.paid.lower (by unfold bank; omega)) (fun p e => inside p (.inl e))


def occurs (d : Tree F false true [goal Q]) (p : Formula) := Used p d

theorem runTree (d : Tree F false true [goal Q]) (ht : d.height+1 < m) (cuts : d.cuts < m)
    (z : Core body o ρ Q i L w) (budget : width Q m ≤ L)
    (pay : Pay w (bank L (reserve L+m+1))) : Found o ρ Q i L F (occurs d) := by
  have cap : (goal Q).depth ≤ L := by unfold R5KFairCompile.width at budget; omega
  obtain ⟨v,f,h,t|t⟩ := decideN body z.lose pay (A := (goal Q).map R5KFairCompile.initial) (by rwa [N.depth_map])
  · rw [N.map_map,fixed_initial] at t
    obtain ⟨v',d',p',s⟩ := positiveRoot (k := reserve L) (z.move h)
      (h.paid.lower (by unfold bank; omega)) t cap
    exact (root_closed d' p' (by omega) (by unfold reserve; omega) s).elim
  rw [N.map_map,fixed_initial] at t
  have a : State body o ρ Q i L v R5KFairCompile.initial false true [goal Q] := by
    refine ⟨z.move h,fun x y m => ?_,rfl,rfl,?_,?_⟩
    · cases m
    · intro A r; obtain rfl := List.mem_singleton.mp r; omega
    intro A r; obtain rfl := List.mem_singleton.mp r; exact t
  exact walk _ d (by unfold R5KFairCompile.width at budget; omega) a (h.paid.lower (by unfold bank; omega))
    (fun _ e => e)

theorem alternative (o : OrderD) (d : Tree F false true [goal Q]) (ht : d.height+1 < m)
    (cuts : d.cuts < m) (budget : width Q m ≤ L) : graph.Script o Q ∨
    ∃ ρ i, Found o ρ Q i L F (occurs d) := by
  by_cases h : ∃ ρ i, Found o ρ Q i L F (occurs d)
  · exact .inr h
  have len : 5 ≤ L := by unfold R5KFairCompile.width at budget; omega
  refine .inl ⟨World,game body o L,rules body o len,_,reserve L+m+1,?_,start body o L _⟩
  intro ρ i w l p a t
  exact h ⟨ρ,i,runTree d ht cuts (w := w) ⟨l,len,a,t⟩ budget p⟩
end R5KFairMobilePairs
