import R5TranslateLowTags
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
open BoundedDef

/-- 在同一张内部翻译图、同一双环境上取出指定的守卫前缀。 -/
theorem prefix_entry (h : Guards R d w) (i : Q.I (ga R d w) n.val σ f)
    (a : Graph.Entry (inL V) F.t f v) (j : N L) (hj : j<w) :
    ∃ g, Q.I (ga R d (R.S j)) n.val σ g ∧ Graph.Entry (inL V) F.t g v := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨syn,A,B,m,t⟩ := i
  obtain ⟨g,fg⟩ := slice L R guardP.pr d
  obtain ⟨b,hb⟩ := R5TranslatePool.valid_set R
  let ω := L.H.natural
  let P := fun u => Mem (inL V) j.val u → Mem (inL V) u (R.S w).val →
    ∀ p, Mem (inL V) p ω → Graph.Entry (inL V) g u p → Mem (inL V) p b →
      ∀ x, Mem (inL V) x Q.d → Q.P.Hit Q.g p n.val A B x → ¬Graph.Entry (inL V) F.t x v
  have smallP : Def (inL V) {id} P := by unfold P; kp_form
  by_contra bad
  suffices s : ∀u, Mem (inL V) u ω → P u by
    exact s w.val w.property ((order L R _ _).mp hj) ((succ R w _).mpr (.inr rfl))
      _ (ga R d w).property ((fg w _).mpr rfl) ((hb _).mpr syn) _ t.1 t a
  apply L.H.innerCore.kp.nat_induct L.H.innerCore.least (.small smallP)
  · intro _ z e
    exact (z _ e).elim
  intro u mu ih y su
  let k : N L := ⟨u,mu⟩
  obtain rfl : y=(R.S k).val := L.H.innerCore.ext _ _ fun l => (su l).trans (succ R k l).symm
  intro less upper p mp pr valid x _ hit truth
  have eq : p=(ga R d (R.S k)).val := congrArg Subtype.val ((fg (R.S k) ⟨p,mp⟩).mp pr)
  subst p
  obtain ⟨z,ok⟩ := (hb (ga R d (R.S k))).mp valid
  have kw : k<w := by
    have sk := (order L R (R.S k) (R.S w)).mpr upper
    rw [R.s,R.M.lt_next_iff,R.M.next] at sk; exact sk
  rcases (succ R k _).mp less with jk|jk
  · rw [h.2 k kw] at hit ok
    obtain ⟨r,_,e,t₁,_,_,t₂,pair,⟨_,_,arg⟩,_⟩ := (Q.branch hit).2.2.2.2.1
      (congrArg Subtype.val (R.left_pair _ _))
    have val := ((conj_iff pair).mp (at_node L.H.innerCore F.row (Q.node e) truth)).1
    simp only [Con,R.left_pair,R.right_pair] at arg
    have c := (R5TranslateEnd.and_child R ok).1
    exact ih jk ((succ R w _).mpr (.inl ((order L R _ _).mp kw))) _ (ga R d k).property
      ((fg k _).mpr rfl) ((hb _).mpr ⟨z,ok.child R c⟩) _ arg.1 arg val
  obtain rfl : j=k := Subtype.ext jk
  exact bad ⟨x,⟨⟨_,ok⟩,A,B,m,hit⟩,truth⟩

def TypedAt (R : RawModel (E L)) (F : Frame L) (σ : Env L) (v d₀ : Obj V) (d w : N L) :=
  Graph.OnDomain (inL V) v d₀ ∧ ∀ i, i < w →
    Typed F σ v 0 (dest R 0 (init R d) i) ∧ Typed F σ v 1 (dest R 1 (init R d) i) ∧
      Typed F σ v 2 (dest R 2 (init R d) i)

theorem typed (D : Decoder R Q.d Y Q.I) (T : Tags J Q) (h : cover R d p)
    (i : Q.I (ga R d (width R p)) n.val σ f) (a : Graph.Entry (inL V) F.t f v)
    (mv : Mem (inL V) v F.d) (sub : Sub (inL V) J.v v) (lv : Graph.OnDomain (inL V) v n.val) :
    TypedAt R F σ v n.val d (width R p) := by
  refine ⟨lv,?_⟩
  intro j hj
  obtain ⟨_,k,t⟩ := prefix_entry h.2 i a j hj
  rw [h.2.2 j hj] at k
  obtain ⟨_,_,_,b,_,u⟩ := entry_and D k t
  obtain ⟨_,_,c,e,y,z⟩ := entry_and D b u
  obtain ⟨_,_,r,s,w,l⟩ := entry_and D e z
  obtain ⟨h₀,h₁,h₂,_⟩ := h.1.2 j hj
  rw [h₀,h₁,h₂]
  exact ⟨read_tag T _ (by decide) c mv sub lv y,read_tag T _ (by decide) r mv sub lv w,
    read_tag T _ (by decide) s mv sub lv l⟩
end
end R5TranslateLow
