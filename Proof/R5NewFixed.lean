import R5NewFixedRead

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
    {L : Obj D → Obj D → Prop} {y g u v : Obj D} {p q i : M.N}
variable {R} (P : Pool W B F) (w : W.has g)
    (E : Equations R (Pool.domain F) g (atoms R A B F V L) (Pool.change B F))
    (T : Tags R A B V t) {d e n b : M.N} {ρ : ThreeSort.Env A.view}

open RealClock.Syntax (order atRow edge_eval cut_eval)
open GapNext.Weak.Syntax (tagGuard ex_eval alt_eval)
variable (H : Ground A.view)

/-- 首两个数原子同时给出同号族槽的截断条件。 -/
theorem regions (a : ReadsAt T F e (pre R) y ρ) : A.region t (ρ.f 0) ∧ A.region t (ρ.f 1) := by
  have s : ReadsAt T F e (Rel R (num R (Raw.succIndex+1)) R.zero (num R 1)) y ρ :=
    a.conjunction.1.conjunction.2
  obtain ⟨_,_,_,_,k⟩ := step s.call
  have h := k.2.1 (R.left_pair _ _)
  simp only [R5TranslateVerified.Rel,R.left_pair,R.right_pair] at h
  exact ⟨s.region 0 (inside h.1.2).1,s.region 1 (inside h.1.2).2⟩

omit [LinearOrder M.N] [Zero M.N] in
theorem cut_clock (a : A.region t (ρ.f 0)) (b : A.region t (ρ.f 1))
    (u : ρ.n 0 = H.zero) (v : ρ.n 1 = H.one) :
    (order.eval ρ ∧ ∀ Z, A.region t Z → RealClock.Syntax.minimum.eval (ρ.top Z)) ↔
      Cut.Clock A H t (ρ.f 0) (ρ.f 1) := by
  simp (disch:=first | exact u | exact v) only [RealClock.Syntax.order,RealClock.Syntax.minimum,
    ThreeSort.Low.eval,ThreeSort.Low.imp_eval,ThreeSort.Low.realEq_eval,ex_eval,alt_eval,
    edge_eval H,ThreeSort.Env.bind,ThreeSort.cons,ThreeSort.Env.top]
  exact ⟨fun ⟨⟨p,q,r⟩,s⟩ => ⟨a,b,p,q,r,s⟩,fun ⟨_,_,p,q,r,s⟩ => ⟨⟨p,q,r⟩,s⟩⟩

include P E in
theorem premise (a : ReadsAt T F e (pre R) y ρ) :
    Sat D g (code R e (pre R)) y ↔
      ρ.n 0 = H.zero ∧ ρ.n 1 = H.one ∧ Cut.Clock A H t (ρ.f 0) (ρ.f 1) := by
  have i := Means.conjunction E (finite P E T tagGuard)
    (Means.conjunction E (finite P E T order) (Means.allTop P E (finite P E T RealClock.Syntax.minimum))) a
  obtain ⟨r,s⟩ := regions T a
  refine i.trans ?_
  simp only [GapNext.Weak.Syntax.tags H]
  exact ⟨fun ⟨⟨u,v⟩,z⟩ => ⟨u,v,(cut_clock H r s u v).mp z⟩,
    fun ⟨u,v,z⟩ => ⟨⟨u,v⟩,(cut_clock H r s u v).mpr z⟩⟩

include P E in
theorem gate_read (a : ReadsAt T F e (gate R) y ρ) :
    Sat D g (code R e (gate R)) y ↔ A.view.upper (ρ.r 0) (ρ.f 1) :=
  finite P E T (.elem 0 1) a

variable {f j : A.view.F} {r x : A.view.R}

include P E in
theorem past_read (z : ρ.n 0 = H.zero) (o : ρ.n 1 = H.one)
    (a : ReadsAt T F e (past R) y (atRow ρ f r j)) :
    Sat D g (code R e (past R)) y ↔ RealClock.Restricts H (ρ.f 0) (ρ.f 1) f r j :=
  (finite P E T cut a).trans (cut_eval H ρ f r j z o)

include P E in
theorem digit_read (z : ρ.n 0 = H.zero) (o : ρ.n 1 = H.one)
    (a : ReadsAt T F e (digit R) y ((atRow ρ f r j).bind .real x)) :
    Sat D g (code R e (digit R)) y ↔ H.edge f r x :=
  (finite P E T (edge 1 1 0) a).trans (edge_eval H 1 1 0 ((atRow ρ f r j).bind .real x) z o)

include P E w in
/-- 对任意内部矩阵，沿原始绑定依次读取前件、行守卫、严格过去与该位。 -/
theorem pieces (s : Spine R b) (m : mem y (Pool.domain F))
    (h : Guard R g (dep R (ax R b)) (ax R b) y) : Pieces T H F g b y := by
  obtain ⟨ρ,a⟩ := start P w E T m s.cover s.checked h
  intro hp
  obtain ⟨z,o,c⟩ := (premise P E T H a.arrow.1).mp hp
  refine ⟨ρ.f 0,ρ.f 1,c,?_⟩
  intro f mf u wu i r wr hg
  have row := (a.arrow.2.top f mf wu).real i wr
  refine ⟨(gate_read P E T row.arrow.1).mp hg,?_⟩
  intro j mj past v wv
  have hist := row.arrow.2.top j mj wv
  refine ⟨(past_read P E T H z o hist.conjunction.1).mpr past,?_⟩
  intro x l wl
  have line := (hist.conjunction.2.real x wl).conjunction.1.arrow.1
  exact digit_read P E T H z o line

end R5NewClock.Proof.Low.Fixed
