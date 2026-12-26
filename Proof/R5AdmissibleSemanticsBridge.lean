import R5AdmissibleSemanticsGuard
import R5AdmissibleSemanticsModel

/-! 外层取 M∪{F} 作为载体，第三类量词相对化到 F。
内层低型码取某个集合 A 加上历史 G，A 无须含全部族。 -/
namespace R5AdmissibleSemantics
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth
variable {U : Type} {V : Relation U} {a b c d e f i j m n p q r s t u v w x y z G A M F : U}
  [Nonempty U] (H : Core V)
include H

/-- 外层的任一内部有限列，只要各项在 M 中，整列也在 M 中。
M 只需传递、含 ω、封闭于并与配对。 -/
theorem finite_parameters (safe : SafeHull V M) (ωM : Mem V H.omega M)
    (pM : Val.FunctionTo V M p) : Mem V p M := by
  obtain ⟨d,domain⟩ := H.valuations M
  obtain ⟨u,e⟩ := H.kp.separate d (Def.mem ident (.const M))
  have L : Val.Local V M u := by
    refine ⟨fun _ m => (domain.1 _).mp ((e _).mp m).1,?_,?_⟩
    · obtain ⟨z,h,k⟩ := domain.2.1
      obtain ⟨y,m,l⟩ := H.least.1.1
      have eq := H.ext z y fun i => iff_of_false (k i) (l i)
      exact ⟨z,(e _).mpr ⟨h,eq.symm ▸ safe.1 _ ωM y m⟩,k⟩
    intro v hv x hx
    obtain ⟨vd,vm⟩ := (e _).mp hv
    obtain ⟨w,wd,ap⟩ := domain.2.2 v vd x hx
    refine ⟨w,(e _).mpr ⟨wd,?_⟩,ap⟩
    obtain ⟨n,fin,_,_,adj⟩ := ap
    obtain ⟨r,m,l⟩ := safe.closed.pair n x (safe.1 _ ωM _ (fin _ H.least.1)) hx
    obtain ⟨z,q,g⟩ := safe.closed.add v r vm m
    have eq : w=z := H.ext w z fun j => (adj j).trans ((or_congr Iff.rfl
      ⟨fun h => H.same_pair h l,by rintro rfl;exact l⟩).trans (g j).symm)
    exact eq.symm ▸ q
  exact ((e _).mp (Valuation.full H L pM)).2

/-- 在 N 中作分离得到 F，并为全语言取得同一张内部真值表。 -/
theorem outer_domain (M R : U) : ∃ F c d t,
    (∀x, Mem V x F ↔ Mem V x M ∧ Sub V x R) ∧ Adjoins V M F c ∧ RowTest V c d t := by
  obtain ⟨F,h⟩ := H.kp.separate M (P:=fun x => Sub V x R) (by unfold GapStudy.Separation.Sub;kp_form)
  obtain ⟨c,k⟩ := H.kp.adjoin M F
  obtain ⟨d,t,l⟩ := H.satisfaction c
  exact ⟨F,c,d,t,h,k,l⟩

omit [Nonempty U] in
/-- 赋值的三个末位依次为 G、i、x。 -/
theorem query_transfer (h : RowTest V a d t) (k : RowTest V c e s)
    (g : Guarded V b p a c) (tree : Tree V b) (l : Mem V f b)
    (mp : Mem V p e) (mg : Mem V G c) (mi : Mem V i c) (mx : Mem V x c)
    (ans : Query V (Val.Append V) f p a d t G i x) :
    Query V (Val.Append V) f p c e s G i x := by
  obtain ⟨_,_,_,_,u,du,pu,v,dv,uv,w,dw,vw,q⟩ := ans
  have eu := app_mem h k mp mg du pu
  have ev := app_mem h k eu mi dv uv
  have ew := app_mem h k ev mx dw vw
  have sub : Sub V p w := fun z m => app_sub vw z (app_sub uv z (app_sub pu z m))
  exact ⟨mp,mi,mx,mg,u,eu,pu,v,ev,uv,w,ew,vw,
    (guarded_agreement H h k g tree l w dw ew sub).mp q⟩

/-- 低型公式对外层大载体的读值可由内层小载体的读值替换。
前提只涉及语法、赋值及载体，不假设真值相合。 -/
theorem read_outer (ad : Adjoins V A G a) (k : RowTest V c e s)
    (g : Guarded V b p a c) (tree : Tree V b) (l : Mem V f b)
    (params : Val.FunctionTo V a p) (sub : Sub V a c) (mi : Mem V i a) (mx : Mem V x a) :
    ReadAt V A f p G i x ↔ Query V (Val.Append V) f p c e s G i x := by
  obtain ⟨d,t,h⟩ := H.satisfaction a
  rw [read_iff H ad h]
  have mg : Mem V G a := (ad _).mpr (.inr rfl)
  have mp : Mem V p e := by
    obtain ⟨n,fin,len,rng⟩ := params
    exact (k.1.1 _).mpr ⟨n,fin,len,fun _ _ q => sub _ (rng _ _ q)⟩
  exact ⟨query_transfer H h k g tree l mp (sub _ mg) (sub _ mi) (sub _ mx),
    query_transfer H k h (flip_guard g) tree l ((h.1.1 _).mpr params) mg mi mx⟩

end R5AdmissibleSemantics
