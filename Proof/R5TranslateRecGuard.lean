import R5TranslateRecPrefix

/-! 保留两个守卫的蕴涵外壳。只检查守卫的良构性，绝不要求守卫成立。 -/
set_option autoImplicit false
namespace R5TranslateRec
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics R5UpperTruth R5TruthScheme
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} {A : Frame L} {G : L.M}
    (J : A.Context G) {n f a b r o s : Obj V}

/-- a → ((b ∧ o) → s)，其中 r 为已识别的 o → s。 -/
def Guards (n f a b r : Obj V) := ∃ o s c y,
  Well (inL V) a n ∧ Well (inL V) b n ∧ Well (inL V) o n ∧ Well (inL V) s n ∧
  Imp (inL V) n r o s ∧ Both (inL V) n c b o ∧ Imp (inL V) n y c s ∧ Imp (inL V) n f a y

def Guarded (n f : Obj V) := ∃ a b r, Guards (V:=V) n f a b r ∧ RecLine J n r

theorem guarded_sound (h : Guarded J n f) : TrueLine (inL V) A.c A.d A.t J.v n f := by
  obtain ⟨a,b,r,⟨o,s,c,y,wa,wb,wo,ws,ir,⟨z,ec,pair⟩,iy,iff'⟩,line⟩ := h
  intro v mv sub fit
  let H := L.H.innerCore
  have wc := kp_well_and H wo.root.1 ec pair wb wo
  rw [imp_iff H A.row iff' wa (imp_build H iy wc ws) mv fit,imp_iff H A.row iy wc ws mv fit,
    node_iff H A.row ec wc mv fit]
  exact fun _ h => (imp_iff H A.row ir wo ws mv fit).mp (rec_true J line v mv sub fit) ((conj_iff pair).mp h).2

theorem wrap (wa : Well (inL V) a J.n) (wb : Well (inL V) b J.n)
    (inst : RecAt A J.v J.n r) :
    ∃ f, Guards (V:=V) J.n f a b r ∧ Guarded J J.n f ∧ Well (inL V) f J.n := by
  have line := (line_iff J).mpr inst
  obtain ⟨D,σ,matchV,_,_,_,_,_,_,_,_,_,o,s,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ir,bo,ws,_⟩ := inst
  let H := L.H.innerCore
  have wo := (interpret H A.row bo J.fin (fun i => J.len.domain (matchV (Display.idx i)))).1
  obtain ⟨c,bc,wc⟩ := make_both H wb wo
  obtain ⟨y,iy⟩ := make_imp H J.n c s
  obtain ⟨f,ef⟩ := make_imp H J.n a y
  have guard : Guards (V:=V) J.n f a b r := ⟨o,s,c,y,wa,wb,wo,ws,ir,bc,iy,ef⟩
  exact ⟨f,guard,⟨a,b,r,guard,line⟩,imp_build H ef wa (imp_build H iy wc ws)⟩

end
end R5TranslateRec
