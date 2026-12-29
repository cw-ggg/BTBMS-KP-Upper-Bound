import KPLevels.Theory
namespace R5KPoints
open GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : X → U}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z : U}

/-- 任给旧头，标记唯一决定了它的第一不可数序数。 -/
theorem first [Nonempty U] (M : Schema.Models V Schema.Marked) (H : HeadData V) :
    FirstUncountable V H.height H.omega := by
  obtain ⟨_,_,w,a,_,_,q,_,t⟩ := Schema.marked_models.mp M
  have e : H.height=a := (t _ _).2.2.1.mp ((H.nameHeight _).mpr rfl)
  have f : H.omega=w := (t _ _).2.2.2.1.mp ((H.nameOmega _).mpr rfl)
  rwa [e,f]

def inverse (V : Relation U) (b h : U) : Request V :=
  ⟨fun x i y => Mem V y x ∧ ∃g, Mem V g b ∧ Graph.Entry V h x g ∧ Graph.Entry V g y i,
    by intro X Γ x y z a b c; kp_form <;> first | exact a.fst _ | exact c.fst _ | exact b.fst _⟩

def readEntry (V : Relation U) : Request V :=
  ⟨fun x i y => Graph.Entry V x i y, fun u v t => Def.entry u v t⟩

structure Cut (V : Relation U) (w a c d p : U) (S : List (Request V)) : Prop where
  elem : Elementary V c d
  numbers : Sub V w d
  start : Mem V w p
  below : Mem V p a
  segment : ∀ x, Mem V x p ↔ Mem V x a ∧ Mem V x d
  lookup : CoversRequest V c d (readEntry V)
  closed : Meets V c d S

variable [Nonempty U]

theorem cut_above (H : Core V) (L : Constructible Truth.checks V)
    (Q : FirstUncountable V a H.omega) (s : SafeHull V c) (ac : Mem V a c)
    (seed : Mem V x a) (S : List (Request V)) :
    ∃ d p, Mem V x p ∧ Cut V H.omega a c d p S := by
  have wa := Q.omega H.kp H.least
  obtain ⟨b,h,t⟩ := H.kp.uniform L (R:=fun i g => Fits V i H.omega g) (a:=a)
    (check_Fits (ident.fst id) (.const _) (.snd _ _)) (fun i m => by
      obtain ⟨g,k⟩ := Q.2.2 i m
      exact ⟨g,k.fits⟩)
  obtain ⟨d,f,e,wd,num,xd,_,_,_,inj,closed⟩ := H.small_core L s (s.1 _ ac _ wa)
    (s.1 _ ac _ seed) ac ac ac (inverse V b h :: readEntry V :: S)
  have inv := closed (inverse V b h) (by simp)
  obtain ⟨p,r⟩ := H.kp.separate a (Def.mem ident (.const d))
  have o : Head.Ord V p := by
    refine ⟨?_,fun _ l => Q.1.2 _ ((r _).mp l).1⟩
    intro y m z l
    obtain ⟨ya,yd⟩ := (r _).mp m
    have za := Q.1.1 _ ya _ l
    obtain ⟨g,gb,ge⟩ := t.1 _ ya
    have fit := (t.2.2 _ _ ge).2.2
    obtain ⟨i,iw,gi⟩ := fit.1 _ l
    obtain ⟨z',zd,zz,gg,_,gh,gj⟩ := inv _ yd _ (num _ iw)
      ⟨z,s.1 _ ac _ za,l,g,gb,ge,gi⟩
    obtain rfl := t.2.1 ya ge gh
    exact (r _).mpr ⟨za,fit.2.2 _ iw _ zz _ l gj gi ▸ zd⟩
  have pa := Q.below H.kp o (inj.restrict (fun _ m => ((r _).mp m).2))
  exact ⟨d,p,(r _).mpr ⟨seed,xd⟩,e,num,(r _).mpr ⟨wa,wd⟩,pa,r,
    closed _ (by simp),fun _ m => closed _ (by simp [m])⟩

theorem two_cuts (H : Core V) (L : Constructible Truth.checks V)
    (Q : FirstUncountable V a H.omega) (s : SafeHull V c) (ac : Mem V a c)
    (S : List (Request V)) :
    ∃ d e p b, Mem V p b ∧ Cut V H.omega a c d p S ∧ Cut V H.omega a c e b S := by
  obtain ⟨d,p,_,l⟩ := cut_above H L Q s ac (Q.omega H.kp H.least) S
  obtain ⟨e,b,m,r⟩ := cut_above H L Q s ac l.below S
  exact ⟨d,e,p,b,m,l,r⟩

end
end R5KPoints
