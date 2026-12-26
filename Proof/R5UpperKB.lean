import R5UpperKBStandard
import R5UpperKBRead

/-! 新的受检实现只剩证明头解释。原 `Internal`、实际 Layer、实际读图。 -/
set_option autoImplicit false
namespace R5UpperKB
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Geo R5AdmissibleModel R5AdmissibleRoot Machine
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} (L : Layer V) {c : Checker} (D : Parts c)

/-- 实际数域上的两个检验。所有燃料、头和程序号均可非标准。 -/
def Accepted (h : N L) := E L (indexOf D.head.code) ((K L).left h) ((K L).right h)

def Record (h x y t : N L) :=
  let P := K L
  let yes := fun e u v b => E L (indexOf D.fuel.code) (P.pair e (P.pair u v)) b
  let a := P.left (P.right h)
  let d := fun z u => a=P.zero ∨ ∃i, a=P.S i ∧ yes i z z u
  d x (P.left t) ∧ d y (P.left (P.right t)) ∧
    yes (P.right (P.right h)) x y (P.right (P.right t))

section Model
variable [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))

theorem proj : R.left = (K L).left ∧ R.right = (K L).right := by
  exact ⟨funext fun i => (left L _ _).mp ((R.fst_graph i _).mpr rfl),
    funext fun i => (right L _ _).mp ((R.snd_graph i _).mpr rfl)⟩

theorem pair_eq : R.pair = (K L).pair := by
  funext x y
  have p := BareRun.equations (BareRun.canonical L.original)
  rw [← R.pair_unpair ((K L).pair x y),(proj L R).1,(proj L R).2,p.left_pair,p.right_pair]

theorem record {h x y t : N L} (e : Cert R D h x y t) : Record L D h x y t := by
  have z : R.zero = (K L).zero := by
    have a := (R.zero_graph R.zero R.zero).mpr rfl
    exact ((BareRun.structureOf (BareRun.canonical L.original)).zero_graph _ _).mp
      ((BareRun.correct (BareRun.canonical L.original) _ _ _).mp a)
  have s : R.S = (K L).S := funext fun i => (next L _ _).mp ((R.succ_graph i _).mpr rfl)
  simp only [Cert,Dom,Yes,(proj L R).1,(proj L R).2,pair_eq L R,z,s] at e
  exact ⟨e.1.imp_right (fun ⟨i,_,v⟩ => ⟨i,v⟩),e.2.1.imp_right (fun ⟨i,_,v⟩ => ⟨i,v⟩),e.2.2⟩

def Through (g : N L → N L) := ∀ k, ∃ x, Guard R D x ∧ k ≤ Len D R x ∧
    ∀ i, i < k → Dig R D x i = g i

theorem fixed {g : N L → N L} (p : Through L D R g) :
    Accepted L D (g R.zero) ∧ ∀ i, Record L D (g R.zero)
      (R.left (g (R.S (R.S (R.S i))))) (R.left (g (R.S (R.S i))))
      (R.right (g (R.S (R.S (R.S i))))) := by
  have step (i) : i < R.S i := by rw [R.s]; exact R.M.lt_next _
  constructor
  · obtain ⟨x,a,b,e⟩ := p (R.S R.zero)
    have v := a.2.1 (lt_of_lt_of_le (step _) b)
    rw [Pass,e _ (step _),(proj L R).1,(proj L R).2] at v
    exact v
  intro i
  let j := R.S (R.S i)
  obtain ⟨x,a,b,e⟩ := p (R.S (R.S j))
  have m := step (R.S j)
  have n := (step j).trans m
  have k : i < R.S (R.S j) := (step i).trans ((step _).trans n)
  have l : R.zero ≤ i := by rw [R.z]; exact R.M.zero i
  have v := a.2.2.2 i (lt_of_lt_of_le k b) (lt_of_lt_of_le m b)
  rw [e _ (lt_of_le_of_lt l k),e _ m,e _ n] at v
  exact record L D R v


theorem initial {g : N L → N L} (p : Through L D R g) :
    Record L D (g R.zero) (R.left (g (R.S (R.S R.zero)))) (g (R.S R.zero))
      (R.right (g (R.S (R.S R.zero)))) := by
  have step (i) : i < R.S i := by rw [R.s]; exact R.M.lt_next _
  let j := R.S (R.S R.zero)
  obtain ⟨x,a,b,e⟩ := p (R.S j)
  have m := step j
  have n := (step (R.S R.zero)).trans m
  have v := a.2.2.1 (lt_of_lt_of_le m b)
  rw [e _ ((step _).trans n),e _ m,e _ n] at v
  exact record L D R v
theorem graph_of {f : N L → N L} (a : Fn R.M f) : ∃ A, Ad R.M A ∧
    ∀ i x, Descent.At (E L) A i x ↔ x = f i := by
  let A := fun z => f (R.M.left z) = R.M.right z
  refine ⟨A,(a.comp R.M.left_fn).eq R.M.right_fn,fun i x => ?_⟩
  rw [Descent.read R]
  simp only [A,R.M.fst,R.M.snd,eq_comm]

theorem certify {g : N L → N L} (dg : Fn R.M g) (p : Through L D R g)
    (close : ∀ A, Ad R.M A → Reals L.source A) :
    ∃ h, Accepted L D h ∧ ∃ A B, Certified L (Record L D) h A B := by
  have a : Fn R.M (fun i => g (R.S (R.S i))) := by rw [R.s]; exact dg.comp R.M.idFn.succ.succ
  have l : Fn R.M R.left := by rw [R.fl]; exact R.M.left_fn
  have r : Fn R.M R.right := by rw [R.fr]; exact R.M.right_fn
  obtain ⟨A,u,b⟩ := graph_of L R (l.comp a)
  obtain ⟨B,v,d⟩ := graph_of L R (r.comp a)
  obtain ⟨h,w⟩ := fixed L D R p
  refine ⟨_,h,A,B,close A u,close B v,fun i => ⟨_,(d _ _).mpr rfl,fun _ e => (d _ _).mp e⟩,?_⟩
  intro i
  exact ⟨_,(b _ _).mpr rfl,fun _ e => ((b _ _).mp e).symm,_,_,_,
    (R.succ_graph _ _).mpr rfl,(b _ _).mpr rfl,(d _ _).mpr rfl,w i⟩

end Model

variable {r g : Obj V} {k : Implementation c}

theorem counter (read : Reads k L.original r)
    (fall : Fall (inL V) L.H.natural L.H.natural r g) :
    ∃ P, Reals L.source P ∧ (∀ x, (∀ y, E L (indexOf k.index) y x → P y) → P x) ∧ ¬∀ x, P x := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨b,h⟩ := L.H.class_kp.separate L.H.natural
    (P:=fun x => ¬∃i, Mem (inL V) i L.H.natural ∧ Graph.Entry (inL V) g i x) (by kp_form)
  refine ⟨Reduct.read L.source b,⟨b,fun _ m => ((h _).mp m).1,rfl⟩,?_,?_⟩
  · intro x step
    refine (h _).mpr ⟨x.property,?_⟩
    rintro ⟨i,m,a⟩
    obtain ⟨j,n,s⟩ := L.H.same_numbers.1.2 _ m
    obtain ⟨y,p,_⟩ := fall.1.2 _ n
    let Y : N L := ⟨y,fall.2.1 _ _ p⟩
    have q := step Y ((read Y x).mp (fall.2.2 i j _ _ s a p))
    exact ((h _).mp q).2 ⟨j,n,p⟩
  intro all
  obtain ⟨i,m,_⟩ := L.H.same_numbers.1.1
  obtain ⟨x,p,_⟩ := fall.1.2 _ m
  exact ((h x).mp (all ⟨x,fall.2.1 _ _ p⟩)).2 ⟨i,m,p⟩

/-- 由具体 N 内降列得实数编码的内部无限分支，每个内部 k 都有通过节点。 -/
theorem through_of_fall (read : Reads (implementation D) L.original r)
    (fall : Fall (inL V) L.H.natural L.H.natural r g) :
    ∃ (_ : LinearOrder (N L)) (_ : _root_.Zero (N L)) (R : RawModel (E L)),
      (∀ A, Ad R.M A → Reals L.source A) ∧ ∃ f, Fn R.M f ∧ Through L D R f := by
  letI : Nonempty (N L) := ⟨(K L).zero⟩
  obtain ⟨P,hp,step,no⟩ := counter L read fall
  have m := Bare.Reglue.arithmetic L.original
  obtain ⟨O,o,z,s,p,_⟩ := m.pa
  obtain ⟨l,u,R,h⟩ := RawModel.of_raw O o z s p (m.ti_with hp)
  refine ⟨l,u,R,?_,?_⟩
  · intro A a
    rw [Geo.Ad,h] at a
    exact m.closed hp a
  by_contra n
  have ti : TI R.M (Cmp R D) := GuardKB.of_noPath (Raw.admissible R (pr_guard D))
    (prog_fn R D.length) (fun a b => dig_fn R D a b) n
  have small : Ad R.M P := by
    rw [Geo.Ad,h]; exact Definable.predicate _ _
  have eq := same D R
  exact no (ti P small (fun x ih => step x fun y e => ih y (eq ▸ e)))

/-- 一张原字母实数，包含固定头、原起点和每一对。逐位证书还覆盖第一条边。 -/
theorem full_branch (read : Reads (implementation D) L.original r)
    (fall : Fall (inL V) L.H.natural L.H.natural r g) :
    ∃ (_ : LinearOrder (N L)) (_ : _root_.Zero (N L)) (R : RawModel (E L)),
    ∃ f A, Reals L.source A ∧ (∀ i x, Descent.At (E L) A i x ↔ x = f i) ∧
      Through L D R f ∧ Accepted L D (f R.zero) ∧
      Record L D (f R.zero) (R.left (f (R.S (R.S R.zero)))) (f (R.S R.zero))
        (R.right (f (R.S (R.S R.zero)))) ∧
      ∀ i, Record L D (f R.zero) (R.left (f (R.S (R.S (R.S i))))) (R.left (f (R.S (R.S i))))
        (R.right (f (R.S (R.S (R.S i))))) := by
  obtain ⟨l,u,R,close,f,a,p⟩ := through_of_fall L D read fall
  obtain ⟨A,b,e⟩ := graph_of L R a
  obtain ⟨h,q⟩ := fixed L D R p
  exact ⟨l,u,R,f,A,close _ b,e,p,h,initial L D R p,q⟩

theorem from_fall (read : Reads (implementation D) L.original r)
    (fall : Fall (inL V) L.H.natural L.H.natural r g) :
    ∃ h, Accepted L D h ∧ ∃ A B, Certified L (Record L D) h A B := by
  obtain ⟨_,_,R,close,f,a,p⟩ := through_of_fall L D read fall
  exact certify L D R a p close

theorem actual_linear (read : Reads (implementation D) L.original r) :
    Linear (inL V) L.H.natural r := by
  letI : Nonempty (N L) := ⟨(K L).zero⟩
  have m := Bare.Reglue.arithmetic L.original
  obtain ⟨O,o,z,s,p,_⟩ := m.pa
  have h : Reals L.source (Reduct.read L.source L.H.natural) := ⟨_,fun _ e => e,rfl⟩
  obtain ⟨_,_,R,_⟩ := RawModel.of_raw O o z s p (m.ti_with h)
  have a : IsStrictTotalOrder (N L) (E L (indexOf (implementation D).index)) := by
    unfold E; rw [same D R]; exact Machine.linear R D
  constructor
  · intro x u t
    exact a.irrefl ⟨x,u⟩ ((read ⟨x,u⟩ ⟨x,u⟩).mp t)
  · intro x y z mx my mz h t
    exact (read ⟨x,mx⟩ ⟨z,mz⟩).mpr (a.trans _ ⟨y,my⟩ _ ((read _ _).mp h) ((read _ _).mp t))
  intro x y mx my
  by_cases p : Graph.Entry (inL V) r x y
  · exact .inl p
  by_cases q : Graph.Entry (inL V) r y x
  · exact .inr (.inr q)
  exact .inr (.inl (congrArg Subtype.val (a.trichotomous ⟨x,mx⟩ ⟨y,my⟩
    (fun e => p ((read _ _).mpr e)) (fun e => q ((read _ _).mpr e)))))

def HeadSound := ∀ {X : Type} [Nonempty X] {W : Relation X} (A : Layer W), A.ActualScene →
  ∀ h, Accepted A D h → ¬∃ P, Reals A.source P ∧
    Descent.Path (E A) (fun y x => ∃ t, Record A D h y x t) P

theorem internal (u : HeadSound D) : Internal (implementation D) := by
  intro X _ W A scene r read
  refine ⟨actual_linear A D read,?_⟩
  rintro ⟨g,fall⟩
  obtain ⟨h,ok,P,Q,cert⟩ := from_fall A D read fall
  exact u A scene h ok ⟨P,cert.1,cert.path (fun _ _ t e => ⟨t,e⟩)⟩

theorem strict (pr : Proofs c R5AdmissibleDomain.S) (u : HeadSound D) :
    R5AdmissibleDomain.sizeS < Bare.pto R5AdmissibleModel.Syntax.D₁Named :=
  theory_strict (implementation D) pr (internal D u)

end
end R5UpperKB
