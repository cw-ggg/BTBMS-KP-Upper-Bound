import R5UpperTruthBridge

/-! 一个固定的二元记录检验程序 k。程序号 e 和输入、燃料都是内部数。 -/
set_option autoImplicit false
namespace R5UpperTruth
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}

def Yes (k : ℕ) (e x y t : N L) := test L k ((kit L).pair e ((kit L).pair x y)) t

def Dom (k : ℕ) (a x : N L) := a=(kit L).zero ∨ ∃d : N L, a=(kit L).S d ∧ ∃t, Yes k d x x t

def Edge (k : ℕ) (a e x y : N L) := Dom k a x ∧ Dom k a y ∧ ∃t, Yes k e x y t

def Cert (k : ℕ) (h x y t : N L) :=
  let P := kit L
  let a := P.left (P.right h)
  let d := fun z u => a=P.zero ∨ ∃i, a=P.S i ∧ Yes k i z z u
  d x (P.left t) ∧ d y (P.left (P.right t)) ∧
    Yes k (P.right (P.right h)) x y (P.right (P.right t))

theorem edge_iff (k : ℕ) (h x y : N L) :
    Edge k ((kit L).left ((kit L).right h)) ((kit L).right ((kit L).right h)) x y ↔
      ∃t, Cert k h x y t := by
  let P := kit L
  let a := P.left (P.right h)
  let d := fun z u => a=P.zero ∨ ∃i, a=P.S i ∧ Yes k i z z u
  have dom (x : N L) : Dom k a x ↔ ∃u, d x u := by
    constructor
    · rintro (z|⟨i,s,t,q⟩)
      · exact ⟨P.zero,.inl z⟩
      exact ⟨t,.inr ⟨i,s,q⟩⟩
    rintro ⟨u,z|⟨i,s,q⟩⟩
    · exact .inl z
    exact .inr ⟨i,s,u,q⟩
  constructor
  · rintro ⟨m,n,t,c⟩
    obtain ⟨u,p⟩ := (dom x).mp m
    obtain ⟨v,q⟩ := (dom y).mp n
    refine ⟨P.pair u (P.pair v t),?_⟩
    have eq := BareRun.equations (BareRun.canonical L.original)
    simp only [Cert,P,kit,eq.left_pair,eq.right_pair]
    exact ⟨p,q,c⟩
  rintro ⟨t,p,q,c⟩
  exact ⟨(dom x).mpr ⟨_,p⟩,(dom y).mpr ⟨_,q⟩,_,c⟩

namespace Frame
variable (A : Frame L)

abbrev num (x : N L) : L.M := ((L.nums A.Z).symm x).val

theorem bnum (x : N L) : Mem (L.named A.Z) (A.num x) L.numObj := x.property

theorem bnum_iff (x : L.M) : Mem (L.named A.Z) x L.numObj ↔ ∃i : N L, A.num i=x := by
  constructor
  · intro h; exact ⟨⟨x.val,h⟩,rfl⟩
  rintro ⟨i,rfl⟩; exact A.bnum i

theorem num_eq (i j : N L) : A.num i=A.num j ↔ i=j :=
  ⟨fun h => Subtype.ext (congrArg (fun z : L.M => z.val) h),congrArg A.num⟩

theorem symbol (k : ℕ) : ∃f : L.M, ∀i j : N L,
    Graph.Entry (L.named A.Z) f (A.num i) (A.num j) ↔ test L k i j := by
  letI : Nonempty L.M := ⟨L.numObj⟩
  obtain ⟨f,_,u⟩ := program_graph A.B k
  exact ⟨f,fun i j => (u _ _).trans (A.original k i j)⟩

/-- 以下每张图都在 M 中。 -/
structure Reader (k : ℕ) where
  l : L.M
  r : L.M
  s : L.M
  f : L.M
  left : ∀i j : N L, Graph.Entry (L.named A.Z) l (A.num i) (A.num j) ↔ j=(kit L).left i
  right : ∀i j : N L, Graph.Entry (L.named A.Z) r (A.num i) (A.num j) ↔ j=(kit L).right i
  succ : ∀i j : N L, Graph.Entry (L.named A.Z) s (A.num i) (A.num j) ↔ j=(kit L).S i
  fuel : ∀i j : N L, Graph.Entry (L.named A.Z) f (A.num i) (A.num j) ↔ test L k i j

theorem reader (k : ℕ) : Nonempty (A.Reader k) := by
  obtain ⟨l,p⟩ := A.symbol Raw.fstIndex
  obtain ⟨r,q⟩ := A.symbol Raw.sndIndex
  obtain ⟨s,t⟩ := A.symbol Raw.succIndex
  obtain ⟨f,u⟩ := A.symbol k
  let P := BareRun.canonical L.original
  let R := BareRun.structureOf P
  refine ⟨⟨l,r,s,f,?_,?_,?_,u⟩⟩
  · exact fun i j => (p i j).trans ((BareRun.correct P _ i j).trans (R.fst_graph _ _))
  · exact fun i j => (q i j).trans ((BareRun.correct P _ i j).trans (R.snd_graph _ _))
  exact fun i j => (t i j).trans ((BareRun.correct P _ i j).trans (R.succ_graph _ _))

namespace Reader
variable {A} {k : ℕ} (R : A.Reader k)

def Pack (x y z : L.M) := Graph.Entry (L.named A.Z) R.l z x ∧ Graph.Entry (L.named A.Z) R.r z y

def Run (e x y : L.M) := ∃a, Mem (L.named A.Z) a L.numObj ∧ R.Pack x y a ∧
    ∃b, Mem (L.named A.Z) b L.numObj ∧ R.Pack e a b ∧
    ∃t, Mem (L.named A.Z) t L.numObj ∧ Graph.Entry (L.named A.Z) R.f b t

def InsideD (a x : L.M) := a=A.num (kit L).zero ∨ ∃d, Mem (L.named A.Z) d L.numObj ∧
    Graph.Entry (L.named A.Z) R.s d a ∧ R.Run d x x

theorem pack (x y z : N L) : R.Pack (A.num x) (A.num y) (A.num z) ↔ (kit L).pair x y=z := by
  have eq := BareRun.equations (BareRun.canonical L.original)
  rw [Pack,R.left,R.right]
  constructor
  · rintro ⟨rfl,rfl⟩; exact eq.pair_unpair z
  rintro rfl
  exact ⟨(eq.left_pair _ _).symm,(eq.right_pair _ _).symm⟩

theorem run (e x y : N L) : R.Run (A.num e) (A.num x) (A.num y) ↔ ∃t, Yes k e x y t := by
  constructor
  · rintro ⟨a,ma,h,b,mb,q,t,mt,c⟩
    obtain ⟨a,rfl⟩ := (A.bnum_iff _).mp ma
    obtain ⟨b,rfl⟩ := (A.bnum_iff _).mp mb
    obtain ⟨t,rfl⟩ := (A.bnum_iff _).mp mt
    obtain rfl := (R.pack x y a).mp h
    obtain rfl := (R.pack e _ b).mp q
    exact ⟨t,(R.fuel _ _).mp c⟩
  rintro ⟨t,c⟩
  exact ⟨_,A.bnum _,(R.pack x y _).mpr rfl,_,A.bnum _,(R.pack e _ _).mpr rfl,
    _,A.bnum _,(R.fuel _ _).mpr c⟩

theorem inside (a x : N L) : R.InsideD (A.num a) (A.num x) ↔ Dom k a x := by
  rw [InsideD,Dom,A.num_eq]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨d,m,s,e⟩
    obtain ⟨d,rfl⟩ := (A.bnum_iff _).mp m
    exact ⟨d,(R.succ d a).mp s,(R.run d x x).mp e⟩
  rintro ⟨d,s,e⟩
  exact ⟨_,A.bnum d,(R.succ d a).mpr s,(R.run d x x).mpr e⟩

end Reader

include A in
theorem graph_edge (k : ℕ) (a e : N L) :
    ∃E : L.M, ∀x y : N L, Graph.Entry (inL V) E.val x.val y.val ↔ Edge k a e x y := by
  letI : Nonempty L.M := ⟨L.numObj⟩
  obtain ⟨R⟩ := A.reader k
  let Q := fun x y => R.InsideD (A.num a) x ∧ R.InsideD (A.num a) y ∧ R.Run (A.num e) x y
  obtain ⟨E,p⟩ := A.B.kp.relation L.numObj L.numObj (R:=Q) (D1.bounded (by
    unfold Q Reader.InsideD Reader.Run Reader.Pack
    kp_form))
  refine ⟨E,fun x y => ((window L A.Z).entry E (A.num x) (A.num y)).symm.trans ?_⟩
  rw [p, and_iff_right (A.bnum x), and_iff_right (A.bnum y)]
  exact and_congr (R.inside a x) (and_congr (R.inside a y) (R.run e x y))

include A in
theorem graph_cert (k : ℕ) (h : N L) : ∃E : L.M, ∀x y : N L,
    Graph.Entry (inL V) E.val x.val y.val ↔ ∃t, Cert k h x y t := by
  obtain ⟨E,g⟩ := A.graph_edge k ((kit L).left ((kit L).right h)) ((kit L).right ((kit L).right h))
  exact ⟨E,fun x y => (g x y).trans (edge_iff k h x y)⟩

end Frame
end
end R5UpperTruth
