import R5TranslateLowFinite
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateLow
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
open R5UpperTruth (Frame MemAt EqualTruth Both memAt_iff)
open R5TranslatePool (Diagram AtomRule Maps)
open R5TranslateRows (Decoder succ)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : Frame L} {G : L.M} {J : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q x y d w n : N L} {f g v : Obj V} {σ : Env L}
variable {s : Bool} {b i e : N L}
open GapStudy.ThreeSort (Low Full)
open R5UpperChecker (put emit)
local notation "World" => GapStudy.ThreeSort.Env
variable {ρ : World F.B.model} {j : ℕ} {u z : Obj V}
open GapStudy.RealClock.Syntax (edge atRow cut cut_eval edge_eval)
local instance piecesM : Nonempty L.M := ⟨L.numObj⟩
variable (D : Decoder R Q.d Y Q.I) (T : Tags J Q)
variable {W H : F.B.model.F} {t X : F.B.model.R}


include D T in
theorem past_read (r : Projections J Q) (l : ρ.n 0=F.B.ground.zero) (m : ρ.n 1=F.B.ground.one)
    (a : AtWorld J R e (past R) n σ v (atRow ρ W t H))
    (i : Q.I (code R e (past R)) n.val σ f) :
    Graph.Entry (inL V) F.t f v ↔ GapStudy.RealClock.Restricts F.B.ground (ρ.f 0) (ρ.f 1) W t H :=
  (finite_low D T cut r.cut a i).trans (cut_eval F.B.ground ρ W t H l m)

include D T in
theorem pair_read_at (r : Projections J Q) (l : ρ.n 0=F.B.ground.zero) (m : ρ.n 1=F.B.ground.one)
    (a : AtWorld J R e (pair R) n σ v ((atRow ρ W t H).bind .real X))
    (i : Q.I (code R e (pair R)) n.val σ f) :
    Graph.Entry (inL V) F.t f v ↔ F.B.ground.edge W t X :=
  (finite_low D T (edge 1 1 0) r.edge a i).trans
    (edge_eval F.B.ground 1 1 0 ((atRow ρ W t H).bind .real X) l m)

/-- 首个数原子保证族第零槽也在守卫检查的跨度内。 -/
theorem AtWorld.first_family (a : AtWorld J R e (pre R) n σ v ρ) :
    Graph.Entry (inL V) v (σ false (dest R 2 e R.zero)) (ρ.f 0).val.val := by
  have h : AtWorld J R e (Rel R (num R (Raw.zeroIndex+1)) R.zero R.zero) n σ v ρ :=
    a.conjunction.1.conjunction.1
  obtain ⟨_,_,_,_,s⟩ := h.call.step
  have g := s.2.1 (R.left_pair _ _)
  simp only [R5TranslateVerified.Rel,R.left_pair,R.right_pair] at g
  exact h.read 2 le_rfl 0 (inside g.1.2).1

theorem AtWorld.top (a : AtWorld J R e (someF R p) n σ v ρ)
    (mu : Mem (inL V) u F.d) (au : Val.Append (inL V) v W.val.val u) :
    AtWorld J R (bind R 2 e (fresh R (neg R p))) p (R.S n)
      (push σ false (fresh R (neg R p)) n.val) u (ρ.top W) :=
  (a.negative.extend (Interprets.family_binder R _) (shift_family ρ W)
    ((F.fam_iff _).mpr ⟨W,rfl⟩) mu au).negative

theorem AtWorld.real (a : AtWorld J R e (allF R 1 p) n σ v ρ)
    (mu : Mem (inL V) u F.d) (au : Val.Append (inL V) v t.val.val u) :
    AtWorld J R (bind R 1 e (fresh R p)) p (R.S n)
      (push σ false (fresh R p) n.val) u (ρ.bind .real t) :=
  a.extend (.inr (.inl ⟨rfl,rfl⟩)) (shift_real ρ t) ((F.real_iff _).mpr ⟨t,rfl⟩) mu au

end
end R5TranslateLow
