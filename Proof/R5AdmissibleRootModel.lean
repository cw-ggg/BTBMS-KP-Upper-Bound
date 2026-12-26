import R5AdmissibleRootProof
import KPLevels.Recursor

/-! 内部序数同构对同一实际程序给出 WO。无外部模型良基假设。 -/
set_option autoImplicit false
namespace R5AdmissibleRoot
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef
variable {U : Type} [Nonempty U] {V : Relation U} {d r b f : U}

theorem rank_linear (M : KP V) (q : Rank V d r b f) : Linear V d r := by
  have value (x : U) (m : Mem V x d) : ∃ i, Graph.Entry V f x i ∧ Head.Ord V i := by
    obtain ⟨i,e,_⟩ := q.2.1.1.2 x m
    exact ⟨i,e,PairLex.member_ord q.1 ((q.2.1.2 i).mpr ⟨_,e⟩)⟩
  constructor
  · intro x m l
    obtain ⟨i,e,_⟩ := value x m
    exact M.no_self i ((q.2.2 _ _ _ _ e e).2.mp l)
  · intro x y z mx my mz xy yz
    obtain ⟨i,p,_⟩ := value x mx
    obtain ⟨j,t,_⟩ := value y my
    obtain ⟨k,u,o⟩ := value z mz
    exact (q.2.2 _ _ _ _ p u).2.mpr
      (o.1 j ((q.2.2 _ _ _ _ t u).2.mp yz) i ((q.2.2 _ _ _ _ p t).2.mp xy))
  · intro x y mx my
    obtain ⟨i,p,o⟩ := value x mx
    obtain ⟨j,t,a⟩ := value y my
    rw [(q.2.2 _ _ _ _ p t).2,(q.2.2 _ _ _ _ p t).1,(q.2.2 _ _ _ _ t p).2]
    exact M.compare o a

variable {c : Checker} (k : Implementation c)

def Reads (A : HeadData V) (r : U) := ∀ x y : Num V,
  Graph.Entry V r x.val y.val ↔ Eliminate.relation A (indexOf k.index) x y

def Ranked (V : Relation U) := ∃ (A : HeadData V) (r b f : U), Reads k A r ∧ Rank V A.omega r b f

theorem valid_of_rank (s : Sound c) (M : KP V) (a : Ranked k V) :
    Valid V (fun _ => True) (Original.wo (declared k s)) := by
  obtain ⟨A,r,b,f,read,q⟩ := a
  apply (Bare.valid_wo A _).mpr
  have num (x : Num V) : Mem V x.val A.omega := (A.numbers _).mp x.property
  have l := rank_linear M q
  unfold Bare.Holds
  rw [(named k s).1,(named k s).2.1]
  constructor
  · refine { irrefl := ?_, trans := ?_, trichotomous := ?_ }
    · intro x y u v
      rcases l.total _ _ (num x.val) (num y.val) with h|h|h
      · exact (u ((read _ _).mp h)).elim
      · exact Subtype.ext (Subtype.ext h)
      · exact (v ((read _ _).mp h)).elim
    · intro x t
      exact l.irrefl _ (num x.val) ((read _ _).mpr t)
    · intro x y z u v
      exact (read _ _).mp (l.trans _ _ _ (num x.val) (num y.val) (num z.val)
        ((read _ _).mpr u) ((read _ _).mpr v))
  · rintro _ ⟨a,_,rfl⟩ prog x _
    apply q.induction M (P := fun i => Mem V i a) (.small (Def.mem ident (.const a))) _ _ (num x)
    intro i m ih
    apply prog ⟨i,(A.numbers _).mpr m⟩ trivial
    exact fun y _ e => ih _ (num y) ((read _ _).mpr e)

variable {Γ Δ : Set Formula}

def ModelRanks (Γ : Set Formula) := ∀ {X : Type} [Nonempty X] (V : Relation X),
  Schema.Models V Γ → Ranked k V

theorem proves (s : Sound c) (pure : ∀ p ∈ Γ, p.firstOrder) (base : Schema.KNamed ⊆ Γ)
    (m : ModelRanks k Γ) : Bare.proves Γ (declared k s) := by
  apply (Bare.proof_iff pure _).mpr
  intro X _ W h
  have a : Schema.Models W Schema.KNamed := fun _ e => h _ (base e)
  exact valid_of_rank k s (Schema.k_models.mp (Schema.forget_K a)).1 (m W h)

theorem consequence (pure : ∀ p ∈ Γ, p.firstOrder) (pure' : ∀ p ∈ Δ, p.firstOrder)
    (imp : ∀ {X : Type} [Nonempty X] (W : Relation X), Schema.Models W Δ → Schema.Models W Γ) :
    Bare.pto Γ ≤ Bare.pto Δ := by
  apply Bare.pto_le
  intro Q a
  apply Bare.otp_le
  apply (Bare.proof_iff pure' _).mpr
  exact fun W h => (Bare.proof_iff pure _).mp a W (imp W h)

/-- 只在 L 中要求数域线序与无内部集合降列。 -/
def Inner (B : DoubleHead V) := ∃ r : Obj V,
  Reads k B.original r ∧ Linear (inL V) B.H.natural r ∧
    ¬∃ g, Fall (inL V) B.H.natural B.H.natural r g

theorem lift_rank (B : DoubleHead V) (h : Inner k B) : Ranked k B.target := by
  letI : Nonempty (Obj V) := ⟨B.H.natural⟩
  obtain ⟨r,e,l,n⟩ := h
  have ranks := B.H.class_kp.rank_below B.H.class_vl B.H.same_numbers
    (B.H.class_kp.omega_ord B.H.same_numbers) B.least.1 B.least.2.1
  obtain ⟨b,g,q⟩ := (ranks _ r (fun _ z => z) l).resolve_left n
  refine ⟨B.lifted,r.val,b.val,g.val,?_,B.H.rank_up q⟩
  intro x y
  obtain ⟨i,rfl⟩ := B.numbers.surjective x
  obtain ⟨j,rfl⟩ := B.numbers.surjective y
  exact (B.H.class_passage.entry r i.val j.val).symm.trans
    ((e i j).trans (B.numbers_iso.rel _ i j))

theorem model_ranks (base : Schema.KNamed ⊆ Γ)
    (h : ∀ {X : Type} [Nonempty X] (W : Relation X), Schema.Models W Γ →
      ∀ B : DoubleHead W, W = B.target → Inner k B) : ModelRanks k Γ := by
  intro X _ W m
  obtain ⟨B,t⟩ := Schema.head_of_named (V := W) (fun _ e => m _ (base e))
  exact t.symm ▸ lift_rank k B (h W m B t)

end R5AdmissibleRoot
