import R5TruthSchemeBind

/-! all x ∈ N ((all y ∈ N (y ∈ x → Q⁺(y))) → Q(x)) → all x ∈ N Q(x).
Q⁺ 与 Q 的关系由 Shift 检验，N 的槽号任意。 -/
set_option autoImplicit false
namespace R5TruthScheme
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth R5AdmissibleSemantics R5UpperTruth
variable {U : Type} {V : Relation U} {a d t n m i j k f g v w x y z p q : U}

def Progress (V : Relation U) (n f i m k p q : U) :=
  Mem V i n ∧ Well V p m ∧ Well V q k ∧ Shift V n p q ∧
  ∃u s b c e r, Imp V n f u s ∧ BAll V n u i m b ∧ BAll V n s i m p ∧
    Imp V m b c p ∧ BAll V m c i k e ∧ Imp V k e r q ∧ MemAt V k r m n

def Induction (V : Relation U) (n f : U) := ∃i m k p q, Progress V n f i m k p q

variable (H : Core V) (R : RowTest V a d t)
include H

theorem make_progress (c : FiniteOrd V n) (s : Check.Succ V n m) (u : Check.Succ V m k)
    (mi : Mem V i n) (wp : Well V p m) (wq : Well V q k) (e : Shift V n p q) :
    ∃f, Progress V n f i m k p q ∧ Well V f n := by
  obtain ⟨r,lr⟩ := make_mem H k m n
  obtain ⟨a,la⟩ := make_imp H k r q
  obtain ⟨b,lb⟩ := make_all H u i a
  obtain ⟨d,ld⟩ := make_imp H m b p
  obtain ⟨g,lg⟩ := make_all H s i d
  obtain ⟨h,lh⟩ := make_all H s i p
  obtain ⟨f,lf⟩ := make_imp H n g h
  refine ⟨f,⟨mi,wp,wq,e,g,h,d,b,a,r,lf,lg,lh,ld,lb,la,lr⟩,?_⟩
  have wm := succ_fin H c s
  have wr := mem_well H lr (succ_fin H wm u) ((u _).mpr (.inr rfl))
    ((u _).mpr (.inl ((s _).mpr (.inr rfl))))
  have wb := all_well H lb wm ((s _).mpr (.inl mi)) (imp_build H la wr wq)
  exact imp_build H lf (all_well H lg c mi (imp_build H ld wb wp)) (all_well H lh c mi wp)

include R
variable [Nonempty U]

theorem progress_true (sh : Progress V n f i m k p q) (mv : Mem V v d)
    (lv : Graph.OnDomain V v n) : Graph.Entry V t f v := by
  obtain ⟨mi,wp,wq,e,g,h,l,b,y,r,lf,lg,lh,ll,lb,ly,lr⟩ := sh
  obtain ⟨X,ei,_⟩ := lv.2 _ mi
  obtain ⟨n',c,j,_⟩ := (R.1.1 _).mp mv
  obtain rfl := H.same_length lv j
  have s := lg.1
  have u := lb.1
  have wm := succ_fin H c s
  have wr := mem_well H lr (succ_fin H wm u) ((u _).mpr (.inr rfl))
    ((u _).mpr (.inl ((s _).mpr (.inr rfl))))
  have wy := imp_build H ly wr wq
  have wb := all_well H lb wm ((s _).mpr (.inl mi)) wy
  have wl := imp_build H ll wb wp
  have wg := all_well H lg c mi wl
  have wh := all_well H lh c mi wp
  rw [imp_iff H R lf wg wh mv ((fits_iff R mv).mpr lv),all_iff H R lg wl mv lv ei,
    all_iff H R lh wp mv lv ei]
  intro step
  obtain ⟨C,safe,ω,ha,hd,_⟩ := H.ready a d t
  have defn : Def V {id} (fun x => Mem V x a → Mem V x X →
      ∀w, Mem V w d → Val.Append V v x w → Graph.Entry V t p w) := by
    have bd : Def V {id} (fun x => Mem V x a → Mem V x X →
        ∀w, Mem V w d → TestAppend V C v x w → Graph.Entry V t p w) := by kp_form
    refine bd.congr fun x => imp_congr_right fun mx => imp_congr_right fun _ =>
      forall_congr' fun w => imp_congr_right fun mw => ?_
    exact imp_congr (test_append H safe.1 ω (safe.1 _ hd _ mv) (safe.1 _ ha _ mx)
      (safe.1 _ hd _ mw)) Iff.rfl
  refine H.kp.induction (.small defn) ?_
  intro x prev mx hx w mw aw
  have lw := kp_push_length H R mw lv s aw
  have ex : Graph.Entry V w n x := (aw.kp_entry H lv).mpr (.inr ⟨rfl,rfl⟩)
  apply (imp_iff H R ll wb wp mw ((fits_iff R mw).mpr lw)).mp (step x mx hx w mw aw)
  apply (all_iff H R lb wy mw lw ((app_sub aw).move ei)).mpr
  intro z mz hz B mb ab
  have lB := kp_push_length H R mb lw u ab
  have ez : Graph.Entry V B m z := (ab.kp_entry H lw).mpr (.inr ⟨rfl,rfl⟩)
  rw [imp_iff H R ly wr wq mb ((fits_iff R mb).mpr lB),
    (memAt_iff H R lr mb lB ez ((app_sub ab).move ex)).2]
  intro zx
  obtain ⟨A,ma,aa⟩ := R.1.2.2 _ mv _ mz
  exact (shift_iff H R e wp wq ma mb (kp_push_length H R ma lv s aa) lB
    (Mapped.insert H lv lw aa aw ab)).mp (prev z zx mz hz A ma aa)

theorem induction_true (sh : Induction V n f) : TrueLine V a d t v n f := by
  obtain ⟨_,_,_,_,_,e⟩ := sh
  intro w mw _ fw
  exact progress_true H R e mw ((fits_iff R mw).mp fw)

end R5TruthScheme
