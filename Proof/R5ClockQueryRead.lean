import R5ClockQueryMatch
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ClockQuery
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified R5TranslateLow
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics
open R5UpperTruth (Frame MemAt EqualTruth Both memAt_iff)
open R5TranslatePool (Diagram AtomRule Maps)
open R5TranslateRows (Decoder succ)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : Frame L} {G : L.M} {J : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q x y d w n b e i : N L} {f g v u : Obj V} {σ τ : Env L}
open R5TranslateRepresent (Transfer)
open GapStudy.RealClock (Restricts)
local instance hasM : Nonempty L.M := ⟨L.numObj⟩
variable {P a D t z W I H X y₀ w₀ : Obj V}

theorem four (row : RowTest (inL V) a D t) (l : Graph.OnDomain (inL V) v n.val)
    (mu : Mem (inL V) u D) (au : Val.Append (inL V) v W u)
    (mw : Mem (inL V) w₀ D) (aw : Val.Append (inL V) u I w₀)
    (my : Mem (inL V) y₀ D) (ay : Val.Append (inL V) w₀ H y₀)
    (mz : Mem (inL V) z D) (az : Val.Append (inL V) y₀ X z) : Tail R n v z W I H X := by
  let K := L.H.innerCore
  have lu := kp_push_length K row mu l (succ R n) au
  have lw := kp_push_length K row mw lu (succ R _) aw
  have ly := kp_push_length K row my lw (succ R _) ay
  have lz := kp_push_length K row mz ly (succ R _) az
  exact ⟨fun _ m => app_sub az _ (app_sub ay _ (app_sub aw _ (app_sub au _ m))),lz,
    (app_sub az).move ((app_sub ay).move ((app_sub aw).move ((au.kp_entry K l).mpr (.inr ⟨rfl,rfl⟩)))),
    (app_sub az).move ((app_sub ay).move ((aw.kp_entry K lu).mpr (.inr ⟨rfl,rfl⟩))),
    (app_sub az).move ((ay.kp_entry K lw).mpr (.inr ⟨rfl,rfl⟩)),(az.kp_entry K ly).mpr (.inr ⟨rfl,rfl⟩)⟩

/-- 小载体上的实际读值。参数列从 n 增至 n+1，第 n 槽占位。 -/
theorem query (row : RowTest (inL V) a D t) (k : Params J v n.val P)
    (mu : Mem (inL V) u D) (au : Val.Append (inL V) P W u)
    (mh : Mem (inL V) H a) (mi : Mem (inL V) I a) (mx : Mem (inL V) X a)
    (s : Slots R σ e (moved R true R.zero b) (Start R F v n))
    (cur : Cursor R true b R.zero b) (sub : Sub (inL V) J.v v) (lv : Graph.OnDomain (inL V) v n.val)
    (h : Tail R n v z y₀ I H X) (r : Reading F Q e (moved R true R.zero b) (ar R n) σ z f)
    (img : Q.I (code R e (moved R true R.zero b)) (ar R n).val (flipped R n σ) g)
    (tr : Transfer J Q D t) :
    Query (inL V) (Val.Append (inL V)) g u a D t H I X ↔ Graph.Entry (inL V) F.t f z := by
  have read {w y l} (mw : Mem (inL V) w D) (aw : Val.Append (inL V) u H w)
      (my : Mem (inL V) y D) (ay : Val.Append (inL V) w I y)
      (ml : Mem (inL V) l D) (al : Val.Append (inL V) y X l) :
      Graph.Entry (inL V) t g l ↔ Graph.Entry (inL V) F.t f z := by
    have tail := four (R:=R) row k.length mu au mw aw my ay ml al
    exact tr cur r (fun _ m => h.sub _ (sub _ m)) img ml tail.len (prefix_data k tail sub lv)
      (match_slots s lv k h tail)
  constructor
  · rintro ⟨_,_,_,_,_,mw,aw,_,my,ay,_,ml,al,u⟩
    exact (read mw aw my ay ml al).mp u
  intro val
  obtain ⟨w,mw,aw⟩ := row.1.2.2 _ mu _ mh
  obtain ⟨y,my,ay⟩ := row.1.2.2 _ mw _ mi
  obtain ⟨l,ml,al⟩ := row.1.2.2 _ my _ mx
  exact ⟨mu,mi,mx,mh,w,mw,aw,y,my,ay,l,ml,al,(read mw aw my ay ml al).mpr val⟩

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem carrier (F : Frame L) (p : L.M) (sm : Val.FunctionTo (inL V) L.c p.val) :
    ∃ A : L.M, Head.Trans (inL V) A.val ∧ Val.FunctionTo (inL V) A.val p.val ∧
      Sub (inL V) F.B.D.val A.val := by
  obtain ⟨A,u,_,hp,hd,_⟩ := (core F.B).ready p F.B.D p
  have tr : Head.Trans (inL V) A.val := by
    intro j mj k mk
    exact u.1 ⟨j,L.trans _ A.property _ mj⟩ mj ⟨k,L.trans _ (L.trans _ A.property _ mj) _ mk⟩ mk
  obtain ⟨_,fin,len,_⟩ := sm
  refine ⟨A,tr,⟨_,fin,len,?_⟩,tr _ hd⟩
  rintro i y ⟨z,l,_,d,_,h,e⟩
  exact tr _ (tr _ (tr _ hp _ l) _ ((e d).mpr (.inr rfl))) _ ((h _).mpr (.inr rfl))
end
end R5ClockQuery
