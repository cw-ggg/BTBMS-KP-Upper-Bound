import R5TranslateShiftsStep

/-! 把 `Claim` 的环境量词还原为两对 `Maps` 的集合码。用同一个 x 的语法测试
    和自由变量测试切片，在模型的原码上作一阶归纳。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5TranslateShifts
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef
open OneY.PairPTO.ACA R5TruthScheme R5TranslatePool R5AdmissibleModel R5UpperTranslation R5UpperKB
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {s : Bool} {x k : N L} {h n m base A B C E' : Obj V} {σ τ : Env L}

theorem test_set (R : RawModel (E L)) (x : N L) {P : Raw.Pred} (p : Raw.PRPred P) :
    ∃b, ∀k : N L, Mem (inL V) k.val b ↔ P R (R.pair x k) := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨c,_,test⟩ := p
  obtain ⟨g,a⟩ := R5AdmissibleModel.graph L.original (Raw.runIndex c)
  obtain ⟨l,d⟩ := R5AdmissibleModel.graph L.original Raw.fstIndex
  obtain ⟨r,e⟩ := R5AdmissibleModel.graph L.original Raw.sndIndex
  let w := L.H.natural
  obtain ⟨b,f⟩ := L.H.class_kp.separate w (P:=fun k => ∃z, Mem (inL V) z w ∧
    Graph.Entry (inL V) l z x.val ∧ Graph.Entry (inL V) r z k ∧ Graph.Entry (inL V) g z R.one.val)
    (by kp_form)
  refine ⟨b,fun k => ?_⟩
  rw [f,and_iff_right (show Mem (inL V) k.val w from k.property)]
  constructor
  · rintro ⟨z,u,v,y,t⟩
    let j : N L := ⟨z,u⟩
    have lz := (R.fst_graph j x).mp ((d j x).mp v)
    have rz := (R.snd_graph j k).mp ((e j k).mp y)
    rw [lz,rz,R.pair_unpair]
    exact (test R j).mp ((R.graph c j _).mp ((a j _).mp t))
  let j := R.pair x k
  intro t
  exact ⟨_,j.property,(d j x).mpr ((R.fst_graph _ _).mpr (R.left_pair _ _).symm),
    (e j k).mpr ((R.snd_graph _ _).mpr (R.right_pair _ _).symm),
    (a j _).mpr ((R.graph c j _).mpr ((test R j).mpr t))⟩

def Tests (R : RawModel (E L)) (s : Bool) (x : N L) (Y : Bool → Obj V) :=
  ∀ t (k : N L), ¬Mem (inL V) k.val (Y t) ↔ t=s ∧ ¬Free R s x k

theorem sets (R : RawModel (E L)) (s : Bool) (x : N L) :
    ∃b Y, (∀k : N L, Mem (inL V) k.val b ↔ Syntax R x k) ∧ Tests R s x Y := by
  obtain ⟨b,t⟩ := test_set R x (pr_syntax Raw.PR.id.left Raw.PR.id.right)
  obtain ⟨c,f⟩ := test_set R x (pr_freeTest s Raw.PR.id.left Raw.PR.id.right)
  refine ⟨b,fun j => if j=s then c else L.H.natural,?_,?_⟩
  · simpa only [R.left_pair,R.right_pair] using t
  intro j k
  by_cases a : j=s
  · simpa only [a,if_true,true_and,R.left_pair,R.right_pair] using not_congr (f k)
  simp only [if_neg a]
  exact iff_of_false (fun v => v k.property) (fun v => a v.1)

def TestPair (V : Relation U) (w h x k Y A C : U) := ∀i, Mem V i w → ∀a, Mem V a w →
  ∀b, Mem V b w → Graph.Entry V A i a → Graph.Entry V C i b → Slot V h a b ∨ i=x ∧ ¬Mem V k Y

variable {Y : Bool → Obj V}
theorem pair_iff (t : Tests R s x Y) (v : Maps L n A B σ) (u : Maps L m C E' τ) :
    TestPair (inL V) L.H.natural h x.val k.val (Y false) A C ∧
    TestPair (inL V) L.H.natural h x.val k.val (Y true) B E' ↔ Allowed R s x h k σ τ := by
  have p {j : Bool} {D F} (a : Codes L n D (σ j)) (b : Codes L m F (τ j)) :
      TestPair (inL V) L.H.natural h x.val k.val (Y j) D F ↔
      ∀i, Slot (inL V) h (σ j i) (τ j i) ∨ j=s ∧ i=x ∧ ¬Free R s x k := by
    constructor
    · intro e i
      have z := e i.val i.property _ (small L v.fin (a.slot i)) _ (small L u.fin (b.slot i))
        (a.get v.fin i) (b.get u.fin i)
      exact z.imp_right fun r => ⟨((t _ _).mp r.2).1,Subtype.ext r.1,((t _ _).mp r.2).2⟩
    intro e i mi y my z mz d f
    obtain rfl := (a.entry ⟨i,mi⟩ y my).mp d
    obtain rfl := (b.entry ⟨i,mi⟩ z mz).mp f
    exact (e ⟨i,mi⟩).imp_right fun r => ⟨congrArg Subtype.val r.2.1,(t _ _).mpr ⟨r.1,r.2.2⟩⟩
  rw [p (j:=false) v.fst u.fst,p (j:=true) v.snd u.snd]
  exact ⟨fun a j => by cases j; exact a.1; exact a.2,fun a => ⟨a false,a true⟩⟩

variable {D : AtomRule (inL V)} (Q : Diagram R D)

def Internal (h x : Obj V) (Y : Bool → Obj V) (k : Obj V) :=
  ∀ n m A B C E' f g, (Mem (inL V) n L.H.natural ∧ Mem (inL V) m L.H.natural ∧
    Lift (inL V) h n m ∧ Mem (inL V) A L.c ∧ Mem (inL V) B L.c ∧ Mem (inL V) C L.c ∧
    Mem (inL V) E' L.c ∧ Bundle Q.P Q.g k n A B f ∧ Bundle Q.P Q.g k m C E' g ∧
    TestPair (inL V) L.H.natural h x k (Y false) A C ∧
    TestPair (inL V) L.H.natural h x k (Y true) B E') → R5TruthScheme.Shift (inL V) h f g

theorem internalFO (h x : Obj V) (Y : Bool → Obj V) : FO (inL V) {id} (Internal Q h x Y) := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  have eq (n m) : Lift (inL V) h n m ↔ Sub (inL V) h n ∧ Check.Succ (inL V) n m :=
    ⟨fun l => ⟨l.sub,l.succ⟩,fun l => ⟨l.1,l.2⟩⟩
  unfold Internal
  iterate 8 apply allFO
  apply FO.imp
  · apply FO.small
    simp only [eq,GapStudy.Separation.Sub,TestPair,Slot]
    kp_form
  apply shiftFO L.H.innerCore (syntaxPool Q.pool) <;> kp_form

theorem claim_iff (t : Tests R s x Y) (a : Syntax R x k) :
    Internal Q h x.val Y k.val ↔ Claim Q s x h k := by
  constructor
  · rintro e n m σ τ f g l ⟨_,A,B,v,p⟩ ⟨_,C,E',u,q⟩ z
    exact e n m A B C E' f g ⟨v.fin _ L.H.same_numbers.1,u.fin _ L.H.same_numbers.1,l,
      v.fst.mem,v.snd.mem,u.fst.mem,u.snd.mem,⟨v.fst.total v.fin,v.snd.total v.fin,p⟩,
      ⟨u.fst.total u.fin,u.snd.total u.fin,q⟩,(pair_iff t v u).mpr z⟩
  rintro e n m A B C E' f g ⟨mn,mm,l,ma,mb,mc,md,⟨b,c,p⟩,⟨d,y,q⟩,z⟩
  obtain ⟨i,r⟩ := recover L ma b
  obtain ⟨j,s'⟩ := recover L mb c
  obtain ⟨i',r'⟩ := recover L mc d
  obtain ⟨j',u'⟩ := recover L md y
  have v : Maps L n A B (fun t => if t then j else i) := ⟨fun w o => L.H.same_numbers.2 w o _ mn,r,s'⟩
  have u : Maps L m C E' (fun t => if t then j' else i') := ⟨fun w o => L.H.same_numbers.2 w o _ mm,r',u'⟩
  exact e l ⟨⟨x,a⟩,A,B,v,p⟩ ⟨⟨x,a⟩,C,E',u,q⟩ ((pair_iff t v u).mp z)

/-- 一阶归纳只在数域中满足 `Syntax R x` 的码上调用局部步骤，x 固定不变。 -/
theorem claim (t : Templates D base) (u : Sub (inL V) base h) (a : Syntax R x k) :
    Claim Q s x h k := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨b,Y,v,w⟩ := sets R s x
  have d : FO (inL V) {id} (fun i => Mem (inL V) i L.H.natural → Mem (inL V) i b →
      Internal Q h x.val Y i) :=
    FO.imp (.small (by kp_form)) (FO.imp (.small (by kp_form)) (internalFO Q h x.val Y))
  refine (claim_iff Q w a).mp (L.H.class_kp.induction d ?_ k.val k.property ((v k).mpr a))
  intro i ih mi e
  let j : N L := ⟨i,mi⟩
  have z := (v j).mp e
  refine (claim_iff Q w z).mpr (step Q t u z ?_)
  intro y c
  have f := z.child R c
  exact (claim_iff Q w f).mp (ih _ ((order L R y j).mp c.1) y.property ((v y).mpr f))

end
end R5TranslateShifts
