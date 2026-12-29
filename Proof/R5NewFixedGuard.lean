import R5NewModesDest

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000
noncomputable section
namespace R5NewClock.Proof.Low.Fixed
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local GapStudy.ThreeSort.Double
open GapStudy.ThreeSort.Local.Obj OneY.PairPTO.ACA R5UpperTranslation R5TranslateVerified
open R5TranslateLow
open R5UpperChecker (emit put)
open GapStudy.RealClock.Syntax (clock cut edge)
variable {M : Model} [LinearOrder M.N] [Zero M.N] (R : RawModel M.pred)
    {D : Basis M} [OrderedBasis D] {W : Scope D} {A : Frame W}
    {B F : Bool → Obj D} {V : Obj D → Obj D → Obj D → Prop} {t : Obj D}
    {L : Obj D → Obj D → Prop} {y g u v : Obj D} {p q x i : M.N}
variable {R} (P : Pool W B F) (w : W.has g)
    (E : Equations R (Pool.domain F) g (atoms R A B F V L) (Pool.change B F))
    (T : Tags R A B V t) {d e n b : M.N} {ρ : ThreeSort.Env A.view}

def value (ρ : ThreeSort.Env A.view) (k i : ℕ) :=
  match k with
  | 0 => T.N (ρ.n i)
  | 1 => T.X (ρ.r i)
  | _ => T.Y (ρ.f i)

structure ReadsAt (F : Bool → Obj D) (e p : M.N) (y : Obj D) (ρ : ThreeSort.Env A.view) : Prop where
  call : Call R e p
  row : mem y (Pool.domain F)
  region : ∀ i, num R i < width R p → A.region t (ρ.f i)
  slot : ∀ k, k ≤ 2 → ∀ i, num R i < width R p →
    R.S (dep R p) < dest R k e (num R i) ∧
    Pool.look F false y (natObj D (dest R k e (num R i))) (value T ρ k i)

include P w E T in
theorem start (m : mem y (Pool.domain F)) (a : cover R (dep R p) p)
    (c : Checked R (init R (dep R p)) p) (h : Guard R g (dep R p) p y) :
    ∃ ρ, ReadsAt T F (init R (dep R p)) p y ρ := by
  let e := init R (dep R p)
  have pick (i : ℕ) : ∃ x r f, num R i < width R p → A.region t f ∧
      Pool.look F false y (natObj D (dest R 0 e (num R i))) (T.N x) ∧
      Pool.look F false y (natObj D (dest R 1 e (num R i))) (T.X r) ∧
      Pool.look F false y (natObj D (dest R 2 e (num R i))) (T.Y f) := by
    by_cases l : num R i < width R p
    · obtain ⟨⟨x,z₀⟩,⟨r,z₁⟩,f,mf,z₂⟩ := typed P E T w a m h _ l
      exact ⟨x,r,f,fun _ => ⟨mf,z₀,z₁,z₂⟩⟩
    exact ⟨R.zero,Classical.choice A.view.real,Classical.choice A.view.fam,fun u => (l u).elim⟩
  choose x r f z using pick
  refine ⟨⟨x,r,f⟩,rootCall c,m,fun i l => (z i l).1,?_⟩
  intro k hk i l
  refine ⟨initial_bound a.1 _ hk _ l,?_⟩
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl
  · exact (z i l).2.1
  · exact (z i l).2.2.1
  exact (z i l).2.2.2

end R5NewClock.Proof.Low.Fixed
