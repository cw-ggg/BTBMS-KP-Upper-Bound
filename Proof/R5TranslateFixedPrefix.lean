import R5TranslateFixedParts

/-! 采用任意实际燃料的逐号前缀。沿用原 Reader 的有界公式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateFixed
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse Truth
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5AdmissibleSemantics
open R5TranslateImp
open R5TranslateNumber (Fuel runAt)
open R5TranslateAtoms (Reader)
open R5TranslateAtoms.Reader (Ready)
open R5TranslateRows (add plus_step plus_zero)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))


variable (C : Machine.Parts R5UpperChecker.checker)

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
include F in
theorem clean (k : N L) : ∃g : L.M, ∀ x y, Graph.Entry (inL V) g.val x y ↔ runAt C k x y := by
  letI : Nonempty L.M := ⟨L.numObj⟩
  obtain ⟨g,a⟩ := run_graph F (Fuel C) k
  obtain ⟨f,_,c⟩ := L.model.clean L.numObj L.numObj g
  let w := L.H.innerCore.passage L.trans L.numObj.property
  refine ⟨f,fun x y => ?_⟩
  constructor
  · intro e
    obtain ⟨z,m,p⟩ := e
    obtain ⟨u,v⟩ := R5TranslatePool.pair_down L (L.trans _ f.property _ m) p
    obtain ⟨b,d,h⟩ := (c ⟨x,u⟩ ⟨y,v⟩).mp ((w.entry f _ _).mpr ⟨z,m,p⟩)
    exact ⟨⟨x,b⟩,⟨y,d⟩,rfl,rfl,(a _ _).mp ((w.entry g _ _).mp h)⟩
  rintro ⟨u,v,rfl,rfl,h⟩
  exact (w.entry f (F.num u) (F.num v)).mp ((c _ _).mpr ⟨u.property,v.property,
    (w.entry g _ _).mpr ((a u v).mpr h)⟩)

variable (D : Reader L)
structure Tracks : Prop where
  run : ∀ e x y : N L, D.hit e.val x.val y.val ↔ runs (Fuel C) e x y
  pos : R5UpperTranslation.GraphOf L (add R (R5TranslateRows.arity J)) D.off

theorem exists_correct : ∃ D : Reader L, Tracks J R C D := by
  obtain ⟨l,a⟩ := R5AdmissibleModel.graph L.original Raw.fstIndex
  obtain ⟨r,b⟩ := R5AdmissibleModel.graph L.original Raw.sndIndex
  obtain ⟨t,c⟩ := R5AdmissibleModel.graph L.original (Fuel C)
  obtain ⟨g,h⟩ := slice L R (R5TranslateRows.pr_add Raw.PR.id.left Raw.PR.id.right) (R5TranslateRows.arity J)
  refine ⟨⟨l,r,t,g⟩,?_,?_⟩
  · intro e x y
    change _ ↔ ∃u, E L (Fuel C) ((K L).pair e ((K L).pair x y)) u
    rw [← pair_eq L R]
    constructor
    · rintro ⟨z,m,u,p,n,v,i,j,w,o,q⟩
      let k : N L := ⟨z,m⟩
      let s : N L := ⟨p,n⟩
      have eq : R.pair x y = s := by
        rw [(R.fst_graph s x).mp ((a s x).mp i),(R.snd_graph s y).mp ((b s y).mp j),R.pair_unpair]
      rw [eq,(R.fst_graph k e).mp ((a k e).mp u), (R.snd_graph k s).mp ((b k s).mp v),R.pair_unpair]
      exact ⟨⟨w,o⟩,(c k ⟨w,o⟩).mp q⟩
    rintro ⟨w,q⟩
    exact ⟨_,(R.pair e (R.pair x y)).property,(a _ _).mpr ((R.fst_graph _ _).mpr (R.left_pair _ _).symm),
      _,(R.pair x y).property,(b _ _).mpr ((R.snd_graph _ _).mpr (R.right_pair _ _).symm),
      (a _ _).mpr ((R.fst_graph _ _).mpr (R.left_pair _ _).symm),
      (b _ _).mpr ((R.snd_graph _ _).mpr (R.right_pair _ _).symm),_,w.property,(c _ _).mpr q⟩
  intro i x
  simpa only [R.left_pair,R.right_pair] using h i x

variable {J R D C}

theorem fill (c : Tracks J R C D) (b : N L) : Ready J D b.val := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  have defn : Def (inL V) {id} (Ready J D) := by
    unfold Reader.Ready Reader.Holds R5TranslateAtoms.Reader.hit R5AdmissibleSemantics.Fits
    kp_form
  let H := L.H.innerCore
  refine H.kp.nat_induct H.least (.small defn) ?_ ?_ _ b.property
  · intro z hz
    have eq : z=R.zero.val := by
      apply H.ext
      intro x
      refine iff_of_false (hz x) ?_
      intro m
      let a : N L := ⟨x,H.ord.1 _ R.zero.property _ m⟩
      have u := (order L R a R.zero).mpr m
      rw [R.z] at u
      exact (R.M.zero a).not_gt u
    subst z
    exact ⟨J.v,J.mv,fun _ m => m,⟨_,(R5TranslateRows.arity J).property,(c.pos R.zero _).mpr (plus_zero R _).symm,
      (fits_iff F.row J.mv).mpr J.len⟩,fun _ m => (hz _ m).elim⟩
  intro a ma ih z sz
  let k : N L := ⟨a,ma⟩
  obtain rfl : z=(R.S k).val := H.kp.same_succ sz (R5TranslateRows.succ R k)
  obtain ⟨v,mv,sv,⟨n,mn,p,d⟩,u⟩ := ih
  have eq : n=(add R (R5TranslateRows.arity J) k).val := congrArg Subtype.val ((c.pos k ⟨n,mn⟩).mp p)
  subst n
  have len := (fits_iff F.row mv).mp d
  obtain ⟨g,r⟩ := clean (F:=F) C k
  obtain ⟨w,mw,ap⟩ := F.row.1.2.2 _ mv _ (F.inside g)
  have ll := kp_push_length H F.row mw len (R5TranslateRows.succ R _) ap
  refine ⟨w,mw,fun _ m => app_sub ap _ (sv _ m),⟨_,(R.S (add R (R5TranslateRows.arity J) k)).property,
    (c.pos (R.S k) _).mpr (plus_step R _ _).symm,(fits_iff F.row mw).mpr ll⟩,?_⟩
  intro e m
  rcases (sz _).mp m with t|rfl
  · obtain ⟨i,l,q,f,h,y,j⟩ := u e t
    exact ⟨i,l,q,f,h,(app_sub ap).move y,j⟩
  refine ⟨_,(add R (R5TranslateRows.arity J) k).property,p,_,F.inside g,(ap.kp_entry H len).mpr (.inr ⟨rfl,rfl⟩),
    fun x _ y _ => (r x y).trans ?_⟩
  constructor
  · rintro ⟨i,j,rfl,rfl,h⟩
    exact ⟨i.property,j.property,(c.run k i j).mpr h⟩
  rintro ⟨i,j,h⟩
  exact ⟨⟨_,i⟩,⟨_,j⟩,rfl,rfl,(c.run k ⟨_,i⟩ ⟨_,j⟩).mp h⟩

end
end R5TranslateFixed
