import R5AdmissibleModelSentence

/-! 环境关系 V 内的集合图。只对有界可定义的坏下标取 ∈ 极小元。 -/
set_option autoImplicit false
namespace R5UpperEnumeration
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second BoundedDef Parse R5AdmissibleModel
variable {X : Type} {V : Relation X} {w ω₁ s d f t i y : X}

/-- 小下标处也要核验无穷。`CheckedKP` 本身只检查固定封闭条件和内部模式。 -/
def Admissible (V : Relation X) (w y : X) : Prop :=
  ∃ a, RealLevel V y a ∧ Mem V w a ∧ CheckedKP V a

def Increasing (V : Relation X) (f : X) : Prop :=
  ∀ i j x y, Graph.Entry V f i x → Graph.Entry V f j y → Mem V i j → Mem V x y

/-- f 是从 0 起编号的可容许序数枚举图 Ω，s 是末下标，d 是定义域，t = Ω(s)。 -/
def Enumerates (V : Relation X) (w s d f t : X) : Prop :=
  Graph.OnDomain V f d ∧ Graph.Entry V f s t ∧ Increasing V f ∧
  (∀ i y, Graph.Entry V f i y → Admissible V w y) ∧
  ∀ y, Upto V t y → Admissible V w y → ∃ i, Graph.Entry V f i y

def HasEnumeration (V : Relation X) : Prop :=
  ∃ ω₁ w, Head.Omega V w ∧ LeastUncountable V ω₁ w ∧
    ∃ s d f t, Check.Succ V ω₁ s ∧ Check.Succ V s d ∧ Enumerates V w s d f t

theorem Admissible.ord (h : Admissible V w y) : Head.Ord V y := by
  obtain ⟨_,l,_⟩ := h
  exact l.ord

theorem Admissible.kp [Nonempty X] (M : KP V) (n : Head.Omega V w)
    (h : Admissible V w y) : ∃ a, RealLevel V y a ∧ Mem V w a ∧
      CheckedKP V a ∧ KP (inner V a) := by
  obtain ⟨a,l,m,c⟩ := h
  exact ⟨a,l,m,c,checked_kp ⟨M,w,n⟩ m c⟩

/-- 域的外延恰为从 0 到 s 的所有下标，包含 s。 -/
theorem Enumerates.indices (h : Enumerates V w s d f t) (b : Check.Succ V s d) (i : X) :
    (∃ x, Graph.Entry V f i x) ↔ Upto V s i := by
  constructor
  · rintro ⟨_,p,m,e⟩
    obtain ⟨_,_,u,q⟩ := h.1.1 p m
    obtain ⟨rfl,rfl⟩ := e.injective q
    exact (b _).mp u
  intro k
  obtain ⟨x,v,_⟩ := h.1.2 i ((b _).mpr k)
  exact ⟨x,v⟩

/-- 值域无遗漏且没有末值以上的额外项。 -/
theorem Enumerates.range (h : Enumerates V w s d f t) (b : Check.Succ V s d) (y : X) :
    (∃ i, Graph.Entry V f i y) ↔ Upto V t y ∧ Admissible V w y := by
  constructor
  · rintro ⟨j,e⟩
    refine ⟨?_,h.2.2.2.1 j y e⟩
    rcases (h.indices b j).mp ⟨y,e⟩ with l|rfl
    · exact .inl (h.2.2.1 _ _ _ _ e h.2.1 l)
    obtain ⟨_,_,u⟩ := h.1.2 j ((b j).mpr (.inr rfl))
    exact .inr ((u _ e).trans (u _ h.2.1).symm)
  exact fun k => h.2.2.2.2 y k.1 k.2

variable [Nonempty X]

/-- 若 Ω(i)=y∈i，则 y 也是坏下标。极小性只用环境 KP 的公式归纳。 -/
theorem no_drop (M : KP V) (o : Head.Ord V d) (g : Graph.OnDomain V f d)
    (inc : Increasing V f) (m : Mem V i d) (e : Graph.Entry V f i y) : ¬Mem V y i := by
  intro bad
  let P := fun j => Mem V j d ∧ ∃ z, Mem V z j ∧ Graph.Entry V f j z
  have bounded : Def V {id} P := by unfold P; kp_form
  obtain ⟨j,⟨mj,z,zj,ej⟩,least⟩ := M.minimal (.small bounded) ⟨i,m,y,bad,e⟩
  have mz := o.1 j mj z zj
  obtain ⟨u,eu,_⟩ := g.2 z mz
  exact least z zj ⟨mz,u,inc z j u z eu ej zj,eu⟩

theorem Enumerates.dominates (h : Enumerates V w s d f t) (M : KP V) (o : Head.Ord V d)
    (m : Mem V i d) (e : Graph.Entry V f i y) : Upto V y i := by
  rcases M.compare (PairLex.member_ord o m) (h.2.2.2.1 _ _ e).ord with k|k|k
  · exact .inl k
  · exact .inr k
  exact (no_drop M o h.1 h.2.2.1 m e k).elim

theorem Enumerates.last_above (h : Enumerates V w s d f t) (M : KP V)
    (o : Head.Ord V ω₁) (a : Check.Succ V ω₁ s) (b : Check.Succ V s d) : Mem V ω₁ t := by
  have os := KP.succ_ord o a
  have l := (a ω₁).mpr (.inr rfl)
  rcases h.dominates M (KP.succ_ord os b) ((b s).mpr (.inr rfl)) h.2.1 with k|k
  · exact (h.2.2.2.1 _ _ h.2.1).ord.1 _ k _ l
  exact k ▸ l

theorem HasEnumeration.to_D₁ (h : HasEnumeration V) (M : KP V) : D₁ V := by
  obtain ⟨ω₁,w,n,q,s,d,f,t,a,b,g⟩ := h
  obtain ⟨c,l,_,k⟩ := g.2.2.2.1 _ _ g.2.1
  exact ⟨M,w,ω₁,t,c,n,(M.w1_iff n _).mp q,g.last_above M q.1 a b,l,k⟩

end R5UpperEnumeration
