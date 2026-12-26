import R5TruthSchemeClock

/-! 时钟成立则存在一张表，每一行都有严格过去，且行查询与内部矩阵等价。 -/
set_option autoImplicit false
namespace R5TruthScheme
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth Formula
open R5AdmissibleModel R5AdmissibleSemantics R5UpperTruth GapStudy.RealClock
noncomputable section
variable {U : Type} {V : Relation U} {a d t n m i f g x v w : U}

def BEx (V : Relation U) (n f i m g : U) := Check.Succ V n m ∧
  ∃p q, Node V f n 4 p ∧ Both V m p q g ∧ MemAt V m q n i

theorem intro_ex (H : Core V) (R : RowTest V a d t) {X : U} (e : BEx V n f i m g)
    (wg : Well V g m) (mv : Mem V v d) (lv : Graph.OnDomain V v n) (ei : Graph.Entry V v i X)
    (mx : Mem V x a) (hx : Mem V x X) (mw : Mem V w d) (aw : Val.Append V v x w)
    (q : Graph.Entry V t g w) : Graph.Entry V t f v := by
  obtain ⟨s,p,b,ef,⟨_,ep,k⟩,eb⟩ := e
  have lw := kp_push_length H R mw lv s aw
  have ex : Graph.Entry V w n x := (aw.kp_entry H lv).mpr (.inr ⟨rfl,rfl⟩)
  have h := memAt_iff H R eb mw lw ex ((app_sub aw).move ei)
  have wp := kp_well_and H wg.root.1 ep k h.1 wg
  obtain ⟨j,c,l,_⟩ := (R.1.1 _).mp mv
  obtain rfl := H.same_length lv l
  have wf := kp_well_ex H c ef s wp
  apply (node_iff H R ef wf mv ((fits_iff R mv).mpr lv)).mpr
  exact (show SomeValue V a d t p v from ⟨x,w,mx,mw,aw,
    (node_iff H R ep wp mw ((fits_iff R mw).mpr lw)).mpr ((conj_iff k).mpr ⟨h.2.mpr hx,q⟩)⟩)

variable [Nonempty U] {L : Layer V} (A : Frame L)
local instance hasM : Nonempty L.M := ⟨L.numObj⟩

def RecAt (v n f : Obj V) := ∃ (D : Display A) (σ : ℕ → Obj V),
  Truth.Match (inL V) A.c v σ D.env ∧ ∃m k l e P b h q g o s u w r c j z a,
  Graph.OnDomain (inL V) P m ∧ A.Low q P ∧ Tree (inL V) b ∧ Mem (inL V) q b ∧
  Fresh (inL V) b h n ∧ (∀i, Mem (inL V) i n → i≠h → ∀x, Mem (inL V) x A.c →
    (Graph.Entry (inL V) P i x ↔ Graph.Entry (inL V) v i x)) ∧
  Swap (inL V) m l e q g ∧ Imp (inL V) n f o s ∧
  Build (inL V) n (σ ∘ Display.idx) order o ∧ Well (inL V) s n ∧
  BEx (inL V) n s (σ 5) m u ∧ Well (inL V) u m ∧ BAll (inL V) m u (σ 1) k w ∧
  Well (inL V) w k ∧ BEx (inL V) k w (σ 5) l r ∧ Well (inL V) r l ∧
  Both (inL V) l r c j ∧ Build (inL V) l (update (update (update σ 5 n) 6 m) 7 k) cut c ∧
  BAll (inL V) l j (σ 0) e z ∧ Well (inL V) z e ∧ EqualTruth (inL V) e z a g ∧
  Build (inL V) e (update (update (update (update σ 5 n) 6 m) 7 k) 8 l) (digit 6 8) a

variable {v n f : Obj V}

theorem rec_at (inst : RecAt A v n f) (mv : Mem (inL V) v A.d) (lv : Graph.OnDomain (inL V) v n) :
    Graph.Entry (inL V) A.t f v := by
  obtain ⟨D,σ,matchV,m,k,l,e,P,b,h,q,g,o,s,u,w,r,c,j,z,a,
    lp,low,tr,root,fr,agree,swap,imp,bo,ws,es,wu,eu,ww,ew,wr,⟨_,er,both⟩,bc,ej,wz,ez,ba⟩ := inst
  let H := L.H.innerCore
  let R := A.row
  have slots (i) := lv.domain (matchV i)
  have ok := interpret H R bo ws.root.1 (fun i => slots (Display.idx i))
  rw [imp_iff H R imp ok.1 ws mv ((fits_iff R mv).mpr lv),
    ok.2 _ mv lv (D.env ∘ Display.idx) (fun i => matchV _)]
  intro order
  obtain ⟨F,_,rows⟩ := A.recursion low D.I D.E (D.clock order)
  obtain ⟨V₁,m₁,a₁⟩ := R.1.2.2 _ mv _ (A.inside F.val)
  have l₁ := kp_push_length H R m₁ lv es.1 a₁
  have t₁ := matchV.kp_next H 5 (emb A F.val) lv a₁
  refine intro_ex H R es wu mv lv (matchV 5) (A.inside F.val) ((A.fam_iff _).mpr ⟨F,rfl⟩) m₁ a₁ ?_
  apply (all_iff H R eu ww m₁ l₁ ((app_sub a₁).move (matchV 1))).mpr
  intro I _ inI V₂ m₂ a₂
  let J : L.M := ⟨I,L.trans _ D.I.val.property _ inI⟩
  let i : A.B.model.R := ⟨J,D.I.property _ inI⟩
  obtain ⟨G,prior,step⟩ := rows i inI
  have l₂ := kp_push_length H R m₂ l₁ eu.1 a₂
  have t₂ := t₁.kp_next H 6 (emb A i.val) l₁ a₂
  obtain ⟨V₃,m₃,a₃⟩ := R.1.2.2 _ m₂ _ (A.inside G.val)
  have l₃ := kp_push_length H R m₃ l₂ ew.1 a₃
  have t₃ := t₂.kp_next H 7 (emb A G.val) l₂ a₃
  refine intro_ex H R ew wr m₂ l₂ ((app_sub a₂).move ((app_sub a₁).move (matchV 5)))
    (A.inside G.val) ((A.fam_iff _).mpr ⟨G,rfl⟩) m₃ a₃ ?_
  apply (node_iff H R er wr m₃ ((fits_iff R m₃).mpr l₃)).mpr
  apply (conj_iff both).mpr
  constructor
  · have k := interpret H R bc wr.root.1 (fun i => l₃.domain (t₃ i))
    exact (k.2 _ m₃ l₃ _ t₃).mpr (D.history F i G prior)
  apply (all_iff H R ej wz m₃ l₃ (t₃ 0)).mpr
  intro X _ mx V₄ m₄ a₄
  obtain ⟨x,rfl⟩ := (A.real_iff _).mp mx
  have l₄ := kp_push_length H R m₄ l₃ ej.1 a₄
  have t₄ := t₃.kp_next H 8 (emb A x.val) l₃ a₄
  have dig := interpret H R ba wz.root.1 (fun i => l₄.domain (t₄ i))
  have wg : Well (inL V) g e := by obtain ⟨_,_,_,_,_,_,_,_,t,_⟩ := swap; exact t
  apply (R5UpperTruth.eq_iff H R ez m₄ l₄ dig.1 wg).mpr
  refine (dig.2 _ m₄ l₄ _ t₄).trans ((D.edge F i G x).trans ((step x).trans ?_))
  have mp : Mem (inL V) P A.d := by
    obtain ⟨t,fin,dom,rng⟩ := low.1
    exact (R.1.1 _).mpr ⟨t,fin,dom,fun _ _ u => (A.ad _).mpr (.inl (rng _ _ u))⟩
  have same : Agree (inL V) L.H.natural A.c h n P V₁ := by
    intro j _ jh jn y my
    rw [a₁.kp_entry H lv]
    constructor
    · intro hy
      have jv := ((es.1 _).mp (lp.domain hy)).resolve_right jn
      exact .inl ((agree j jv jh y my).mp hy)
    rintro (hy|⟨e,_⟩)
    · exact (agree j (lv.domain hy) jh y my).mpr hy
    exact (jn e).elim
  exact eval_iff A swap tr root fr mp lp m₁ l₁ same (A.inside i.val) (A.inside G.val)
    (A.inside x.val) m₂ a₂ m₃ a₃ m₄ a₄

end
end R5TruthScheme
