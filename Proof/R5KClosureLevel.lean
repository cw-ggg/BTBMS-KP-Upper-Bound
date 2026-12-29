import R5KClosureLaws

/-! In a marked model the levels satisfying induction form a real.
The program interpretation specializes KPLevels.Scene to a plain head. -/
set_option autoImplicit false
namespace R5KClosure
open OneY.PairPTO.ACA Raw OmegaY.PTO.Gap Thin Reduct GapStudy.Separation BoundedDef
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
    {f g h : X → U} (H : HeadData V)
def program (k : ℕ) (x y : U) :=
  InFrame V H.carrier ((BareRun.formula k).form 0 1 2) (histEnv H.omega x y)

theorem test_program (k : ℕ) (u : Term Γ f) (v : Term Γ g) :
    Def V Γ (fun z => program H k (f z) (g z)) := by
  apply check_frame (σ:=fun j x => histEnv H.omega (f x) (g x) j)
  intro j
  by_cases m : j=0
  · subst j;exact .const _
  by_cases n : j=1
  · subst j;exact u
  simp only [histEnv,m,n,if_false];exact v

theorem program_iff (k : ℕ) (x y : Reduct.Num V) :
    program H k x.val y.val ↔ Eliminate.relation H k x y := by
  let σ : ℕ → Old V := histEnv (NatPlus.wObj H) (OldInduction.old H x) (OldInduction.old H y)
  have e : (fun j => (σ j).val)=histEnv H.omega x.val y.val := by
    funext j;unfold σ histEnv;split_ifs <;> rfl
  have fit (i) : frame H.carrier (fun j => (σ j).val) (HeadTest.slot i)=(σ i).val := by
    by_cases l : i=0
    · subst i;rfl
    by_cases u : i=1
    · subst i;rfl
    simp (disch:=omega) [frame,HeadTest.slot,l,u]
  unfold program InFrame
  rw [←e]
  exact (HeadTest.correct ((BareRun.formula k).small 0 1 2) (H:=H) (σ:=σ)
    ⟨rfl,fit⟩).trans ((BareRun.formula k).read _ _ _)

def test (s : ℕ) (k x y : U) :=
  ∃ a, Mem V a H.omega ∧ ∃ b, Mem V b H.omega ∧
    program H fstIndex a k ∧ program H sndIndex a x ∧
    program H fstIndex b k ∧ program H sndIndex b y ∧ program H s a b

theorem test_def (s : ℕ) (u : Term Γ f) (v : Term Γ g) (w : Term Γ h) :
    Def V Γ (fun z => test H s (f z) (g z) (h z)) := by
  unfold test
  apply dSome (.const _)
  apply dSome (.const _)
  exact (test_program H _ ((Term.snd _ _).fst id) ((u.fst id).fst id)).and
    ((test_program H _ ((Term.snd _ _).fst id) ((v.fst id).fst id)).and
    ((test_program H _ (.snd _ _) ((u.fst id).fst id)).and
    ((test_program H _ (.snd _ _) ((w.fst id).fst id)).and
    (test_program H _ ((Term.snd _ _).fst id) (.snd _ _)))))

theorem test_iff (R : Raw (Eliminate.relation H)) (s : ℕ) (k x y : Num V) :
    test H s k.val x.val y.val ↔ slice R s k x y := by
  constructor
  · rintro ⟨a,ma,b,mb,u,v,w,z,e⟩
    let A : Num V := ⟨a,(H.numbers _).mpr ma⟩
    let B : Num V := ⟨b,(H.numbers _).mpr mb⟩
    have p := (R.fst_graph A k).mp ((program_iff H _ _ _).mp u)
    have q := (R.snd_graph A x).mp ((program_iff H _ _ _).mp v)
    have r := (R.fst_graph B k).mp ((program_iff H _ _ _).mp w)
    have t := (R.snd_graph B y).mp ((program_iff H _ _ _).mp z)
    unfold slice
    rw [show R.pair k x = A by rw [p,q,R.pair_unpair],
      show R.pair k y = B by rw [r,t,R.pair_unpair]]
    exact (program_iff H _ _ _).mp e
  intro e
  exact ⟨_,(H.numbers _).mp (R.pair k x).property,_,(H.numbers _).mp (R.pair k y).property,
    (program_iff H _ (R.pair k x) k).mpr ((R.fst_graph _ _).mpr (R.left_pair _ _).symm),
    (program_iff H _ (R.pair k x) x).mpr ((R.snd_graph _ _).mpr (R.right_pair _ _).symm),
    (program_iff H _ (R.pair k y) k).mpr ((R.fst_graph _ _).mpr (R.left_pair _ _).symm),
    (program_iff H _ (R.pair k y) y).mpr ((R.snd_graph _ _).mpr (R.right_pair _ _).symm),
    (program_iff H _ (R.pair k x) (R.pair k y)).mpr e⟩

def internal (s : ℕ) (d k : U) := ∀ t, Mem V t d →
  (∀ x, Mem V x H.omega → (∀ y, Mem V y H.omega → test H s k y x → Mem V y t) → Mem V x t) →
    ∀ x, Mem V x H.omega → Mem V x t

theorem internal_def (s : ℕ) (d : U) : Def V {id} (internal H s d) := by
  unfold internal
  apply dAll (.const _)
  apply Def.imp
  · apply dAll (.const _)
    apply Def.imp
    · apply dAll (.const _)
      exact (test_def H _ (((ident.fst id).fst id).fst id) (.snd _ _) ((Term.snd _ _).fst id)).imp
        (Def.mem (.snd _ _) (((Term.snd _ _).fst id).fst id))
    exact Def.mem (.snd _ _) ((Term.snd _ _).fst id)
  apply dAll (.const _)
  exact Def.mem (.snd _ _) ((Term.snd _ _).fst id)

theorem internal_iff (R : Raw (Eliminate.relation H)) (s : ℕ) {d : U} (a : AllReals V H.omega d)
    (k : Num V) : internal H s d k.val ↔ Induct (Reals V) (slice R s k) := by
  constructor
  · rintro h _ ⟨t,ht,rfl⟩ u x
    have b := (a _).mpr fun i m => (H.numbers _).mp (ht i m)
    refine h t b ?_ _ ((H.numbers _).mp x.property)
    intro j mj ih
    refine u ⟨j,(H.numbers _).mpr mj⟩ (fun y l => ?_)
    exact ih _ ((H.numbers _).mp y.property) ((test_iff H R s k y ⟨j,(H.numbers _).mpr mj⟩).mpr l)
  intro h t ht u x mx
  have b : RealObj V t := fun i m => (H.numbers _).mpr (((a _).mp ht) i m)
  refine h _ ⟨t,b,rfl⟩ ?_ ⟨x,(H.numbers _).mpr mx⟩
  intro j ih
  refine u _ ((H.numbers _).mp j.property) (fun y my l => ?_)
  exact ih ⟨y,(H.numbers _).mpr my⟩ ((test_iff H R s k ⟨y,(H.numbers _).mpr my⟩ j).mp l)

/-- The quantifier over induction predicates is bounded by the actual set
of reals of this marked model. -/
theorem levels [Nonempty U] (m : Schema.Models V Schema.Marked)
    (R : Raw (Eliminate.relation H)) (s : ℕ) :
    Reals V (fun k => Induct (Reals V) (slice R s k)) := by
  obtain ⟨M,l,w,a,_,n,q,_,t⟩ := Schema.marked_models.mp m
  obtain ⟨d,_,u,_⟩ := M.reals l n q
  have e : H.omega = w := (t H.omega H.omega).2.2.2.1.mp ((H.nameOmega _).mpr rfl)
  rw [←e] at u
  obtain ⟨y,b⟩ := M.separate H.omega (internal_def H s d)
  refine ⟨y,fun i h => (H.numbers _).mpr ((b _).mp h).1,?_⟩
  funext k
  exact propext ((b k.val).trans ((and_iff_right ((H.numbers _).mp k.property)).trans
    (internal_iff H R s u k)))
end R5KClosure
