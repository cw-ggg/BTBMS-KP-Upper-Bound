import R5TruthLogicDiagram
import R5TruthLogicBuild
import R5TruthLogicCircuit

/-! 上界证明带可采用的逻辑叶。语法谓词与层、头、前缀、真值表无关。 -/
set_option autoImplicit false
namespace R5TruthLogic
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second BoundedDef Parse Truth R5AdmissibleSemantics R5AdmissibleModel
variable {U : Type} {V : Relation U} {a d t n f g : U}

def Intro (V : Relation U) (n f : U) :=
  ∃ m i p q B C e z, Mem V i n ∧ Put V n m i p q ∧ GuardPut V n m i B C ∧
    Ex V n m B e p ∧ Imp V n z q e ∧ Guard V n C f z

def Spec (V : Relation U) (n f : U) :=
  ∃ m i p q B C e z, Mem V i n ∧ Put V n m i p q ∧ GuardPut V n m i B C ∧
    All V n m B e p ∧ Imp V n z e q ∧ Guard V n C f z

def Law (V : Relation U) (n f : U) :=
  ∃ m p q q' B e z l r, Well V p m ∧ Shift V n m q' q ∧ Imp V m z p q' ∧
    All V n m B l z ∧ Ex V n m B e p ∧ Imp V n r e q ∧ Imp V n f l r

def Refl (V : Relation U) (n f : U) := ∃ i, Mem V i n ∧ EqAt V n f i i

def Logical (V : Relation U) (n f : U) :=
  Taut V n f ∨ Refl V n f ∨ Replace V n f ∨ Intro V n f ∨ Spec V n f ∨ Law V n f

variable [Nonempty U] (H : Core V) (row : RowTest V a d t)
include H row

theorem intro_sound (h : Intro V n f) : TrueLine V a d t g n f := by
  obtain ⟨m,i,p,q,B,C,e,z,mi,k,l,b,u,r⟩ := h
  obtain ⟨wp,wq⟩ := Ren.well k
  have we := b.well H wq.root.1 wp
  intro v mv _ fv
  have lv := (fits_iff row mv).mp fv
  obtain ⟨x,mx,ix⟩ := fv.1 _ mi
  obtain ⟨w,mw,ap⟩ := row.1.2.2 _ mv _ mx
  have lw := kp_push_length H row mw lv b.1 ap
  apply r.prove H row (imp_build H u wq we) mv fv
  intro c
  rw [imp_iff H row u wq we mv fv,b.eval H row wp mv lv]
  exact fun vq => ⟨x,w,mx,mw,ap,l.read H row mv mw lv lw ap ix c,
    (k.read H row mv mw lv lw ap ix).mpr vq⟩

theorem spec_sound (h : Spec V n f) : TrueLine V a d t g n f := by
  obtain ⟨m,i,p,q,B,C,e,z,mi,k,l,b,u,r⟩ := h
  obtain ⟨wp,wq⟩ := Ren.well k
  have we := b.well H wq.root.1 wp
  intro v mv _ fv
  have lv := (fits_iff row mv).mp fv
  obtain ⟨x,mx,ix⟩ := fv.1 _ mi
  obtain ⟨w,mw,ap⟩ := row.1.2.2 _ mv _ mx
  have lw := kp_push_length H row mw lv b.succ ap
  apply r.prove H row (imp_build H u we wq) mv fv
  intro c
  rw [imp_iff H row u we wq mv fv]
  exact fun ve => (k.read H row mv mw lv lw ap ix).mp
    (b.use H row wp mv lv mx mw ap (l.read H row mv mw lv lw ap ix c) ve)

theorem law_sound (h : Law V n f) : TrueLine V a d t g n f := by
  obtain ⟨m,p,q,q',B,e,z,l,r,wp,s,k,u,b,h,j⟩ := h
  obtain ⟨wq',wq⟩ := Ren.well s
  have wz := imp_build H k wp wq'
  have wl := u.well H wq.root.1 wz
  have we := b.well H wq.root.1 wp
  intro v mv _ fv
  have lv := (fits_iff row mv).mp fv
  rw [imp_iff H row j wl (imp_build H h we wq) mv fv,imp_iff H row h we wq mv fv,
    b.eval H row wp mv lv]
  rintro vl ⟨x,w,mx,mw,ap,c,y⟩
  have lw := kp_push_length H row mw lv b.1 ap
  have vz := u.use H row wz mv lv mx mw ap c vl
  exact (s.read H row mv mw lv lw ap).mp
    ((imp_iff H row k wp wq' mw ((fits_iff row mw).mpr lw)).mp vz y)

theorem logical_sound (h : Logical V n f) : TrueLine V a d t g n f := by
  rcases h with h|⟨i,mi,e⟩|h|h|h|h
  · exact taut_sound H row h
  · intro v mv _ fv
    obtain ⟨_,_,u⟩ := fv.1 _ mi
    exact (eq_iff H row e mv ((fits_iff row mv).mp fv) u u).2.mpr rfl
  · exact replace_sound H row h
  · exact intro_sound H row h
  · exact spec_sound H row h
  exact law_sound H row h

/-- 可直接作为 Translate 的 extra。 -/
def extra : R5UpperKB.Leaves := fun {_} _ {W} _ _ => Logical (inL W)

omit H row [Nonempty U] in
theorem leaf_sound : R5UpperKB.LeafSound extra := by
  intro X _ W A F G J n f h _
  letI : Nonempty (Obj W) := ⟨J.v⟩
  exact logical_sound A.H.innerCore F.row h

end R5TruthLogic
