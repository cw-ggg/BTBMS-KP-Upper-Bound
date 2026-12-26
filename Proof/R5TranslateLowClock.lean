import R5TranslateLowSpine
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateLow
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified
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
    {p q x y d w n : N L} {f g v : Obj V} {σ : Env L}
local instance hasM : Nonempty L.M := ⟨L.numObj⟩

/-- 自由槽来自参数列 P。查询槽 H,i,x 映到右侧 F,i,H,x 的后 3 个槽。 -/
def ClockQuery (F : Frame L) (v m k l r g : Obj V) := ∃P q a b c e,
  QueryAt F P q a ∧ Check.Succ (inL V) a b ∧ Check.Succ (inL V) b c ∧ Check.Succ (inL V) c e ∧
  Align (inL V) e r q g (fun j t => Common (inL V) P v j t ∨ j=a ∧ t=k ∨ j=b ∧ t=m ∨ j=c ∧ t=l)

/-- 当前真实前提、时钟域测试、截断和配对片段。省去无用的逆向要求。 -/
def ClockPieces (F : Frame L) (v pre gate past digit : Obj V) :=
  Graph.Entry (inL V) F.t pre v → ∃ I E : F.B.model.F, GapStudy.RealClock.Clock F.B.ground I E ∧
    ∀ (W : F.B.model.F) u, Mem (inL V) u F.d → Val.Append (inL V) v W.val.val u →
    ∀ (i : F.B.model.R) w, Mem (inL V) w F.d → Val.Append (inL V) u i.val.val w →
    Graph.Entry (inL V) F.t gate w → F.B.model.upper i I ∧
    ∀ (H : F.B.model.F), GapStudy.RealClock.Restricts F.B.ground I E W i H →
    ∀ y, Mem (inL V) y F.d → Val.Append (inL V) w H.val.val y →
    Graph.Entry (inL V) F.t past y ∧ ∀ (x : F.B.model.R) z,
      Mem (inL V) z F.d → Val.Append (inL V) y x.val.val z →
      (Graph.Entry (inL V) F.t digit z ↔ F.B.ground.edge W i x)

def ClockData (J : F.Context G) (Q : Diagram R A) (b n : N L) (σ : Env L) :=
  let m := R.S n
  let k := R.S m
  let l := R.S k
  let r := R.S l
  let τ := push (push σ false (Fname R b) n.val) false (iname R b) m.val
  let η := push τ false (Hname R b) k.val
  let γ := push η false (xname R b) l.val
  ∀ a t c y g, Q.I (code R (e₀ R b) (pre R)) n.val σ a →
    Q.I (code R (e₂ R b) (gate R)) k.val τ t → Q.I (code R (e₃ R b) (past R)) l.val η c →
    Q.I (code R (e₄ R b) (pair R)) r.val γ y → Q.I (code R (e₄ R b) b) r.val γ g →
    ∀ v, Mem (inL V) v F.d → Sub (inL V) J.v v →
      TypedAt R F σ v n.val (dep R (ax R b)) (width R (ax R b)) →
      ClockPieces F v a t c y ∧ ClockQuery F v m.val k.val l.val r.val g

variable (D : Decoder R Q.d Y Q.I) (T : Tags J Q)
include D T in
theorem solve {b : N L} (data : ClockData J Q b n σ)
    (ia : Q.I (code R (e₀ R b) (pre R)) n.val σ g)
    (i : Q.I (solveCode R b) n.val σ f) (mv : Mem (inL V) v F.d) (sub : Sub (inL V) J.v v)
    (ty : TypedAt R F σ v n.val (dep R (ax R b)) (width R (ax R b)))
    (a : Graph.Entry (inL V) F.t g v) : Graph.Entry (inL V) F.t f v := by
  obtain ⟨_,j,exF⟩ := ex_read D T (k:=2) le_rfl i
  obtain ⟨_,s,allI⟩ := all_read D T (k:=1) (by decide) j
  obtain ⟨_,_,it,ih,arrow⟩ := D.imp s
  obtain ⟨_,h,exH⟩ := ex_read D T (k:=2) le_rfl ih
  obtain ⟨_,_,_,root,pair,ic,iu⟩ := D.and h
  obtain ⟨_,iz,allX⟩ := all_read D T (k:=1) (by decide) iu
  obtain ⟨_,_,idg,iq,eq⟩ := pair_read D iz
  obtain ⟨p,P,q,_,_,_,_,k,ab,bc,ce,link⟩ := data _ _ _ _ _ ia it ic idg iq v mv sub ty
  obtain ⟨I,E,clock,parts⟩ := p a
  obtain ⟨W,_,rows⟩ := F.recursion k.2 I E clock
  let K := L.H.innerCore
  have lv := ty.1
  obtain ⟨u,mu,au⟩ := F.row.1.2.2 _ mv _ (F.inside W.val)
  have lu := kp_push_length K F.row mu lv (succ R n) au
  have su : Sub (inL V) J.v u := fun _ e => app_sub au _ (sub _ e)
  refine exF _ mv sub lv _ (F.inside W.val) ((F.fam_iff _).mpr ⟨W,rfl⟩) _ mu au
    ((allI _ mu su lu).mpr ?_)
  intro j _ hj w mw aw
  obtain ⟨i,rfl⟩ := (F.real_iff _).mp hj
  have lw := kp_push_length K F.row mw lu (succ R _) aw
  apply (imp_iff K F.row arrow (D.well it) (D.well ih) mw ((fits_iff F.row mw).mpr lw)).mpr
  intro gate
  obtain ⟨hi,rest⟩ := parts W u mu au i w mw aw gate
  obtain ⟨H,prior,ans⟩ := rows i hi
  obtain ⟨y,my,ay⟩ := F.row.1.2.2 _ mw _ (F.inside H.val)
  have ly := kp_push_length K F.row my lw (succ R _) ay
  have sw : Sub (inL V) J.v w := fun _ e => app_sub aw _ (su _ e)
  have sy : Sub (inL V) J.v y := fun _ e => app_sub ay _ (sw _ e)
  obtain ⟨past,digit⟩ := rest H prior y my ay
  refine exH _ mw sw lw _ (F.inside H.val) ((F.fam_iff _).mpr ⟨H,rfl⟩) _ my ay ?_
  apply (node_iff K F.row root (D.well h) my ((fits_iff F.row my).mpr ly)).mpr
  refine (conj_iff pair).mpr ⟨past,(allX _ my sy ly).mpr ?_⟩
  intro X _ hx z mz az
  obtain ⟨x,rfl⟩ := (F.real_iff _).mp hx
  have lz := kp_push_length K F.row mz ly (succ R _) az
  have sz : Sub (inL V) v z := fun _ e => app_sub az _ (app_sub ay _ (app_sub aw _ (app_sub au _ e)))
  apply (R5UpperTruth.eq_iff K F.row eq mz lz (D.well idg) (D.well iq)).mpr
  refine (digit x z mz az).trans ((ans x).trans (query_iff k ab bc ce link ?_ sz mz lz
    (F.inside H.val) (F.inside i.val) (F.inside x.val)))
  rintro _ _ (old|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact .inl old
  · exact .inr (.inl ⟨rfl,(app_sub az).move ((ay.kp_entry K lw).mpr (.inr ⟨rfl,rfl⟩))⟩)
  · exact .inr (.inr (.inl ⟨rfl,(app_sub az).move ((app_sub ay).move ((aw.kp_entry K lu).mpr (.inr ⟨rfl,rfl⟩)))⟩))
  exact .inr (.inr (.inr ⟨rfl,(az.kp_entry K ly).mpr (.inr ⟨rfl,rfl⟩)⟩))

include D T in
theorem clock_true {b : N L} (h : Clock R b p) (i : I J Q p n.val σ f)
    (data : Spine R (moved R true R.zero b) → ClockData J Q (moved R true R.zero b) n σ) :
    TrueLine (inL V) F.c F.d F.t J.v n.val f := by
  obtain ⟨_,c,t,rfl,_⟩ := h
  have u := i.2
  rw [ax_eq] at c t u
  have k := spine _ c t
  change Q.I (imp R _ (code R (e₀ R _) _)) _ _ _ at u
  rw [k.equation] at u
  obtain ⟨_,_,ia,is,im⟩ := D.imp u
  obtain ⟨_,_,io,iz,im'⟩ := D.imp is
  intro v mv sub fit
  apply (imp_iff L.H.innerCore F.row im (D.well ia) (D.well is) mv fit).mpr
  intro guard
  apply (imp_iff L.H.innerCore F.row im' (D.well io) (D.well iz) mv fit).mpr
  exact solve D T (data k) io iz mv sub (typed D T c ia guard mv sub ((fits_iff F.row mv).mp fit))
end
end R5TranslateLow
