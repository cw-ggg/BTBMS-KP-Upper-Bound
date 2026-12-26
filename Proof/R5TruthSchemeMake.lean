import R5TruthSchemeRec

/-! 从槽、参数列及矩阵证书产生具体递归公理码。 -/
set_option autoImplicit false
namespace R5TruthScheme
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth Formula
open R5AdmissibleModel R5AdmissibleSemantics R5UpperTruth
variable {U : Type} {V : Relation U} {n m i j g p q : U} (H : Core V)
include H

theorem make_both (a : Well V p n) (b : Well V q n) : ∃f, Both V n f p q ∧ Well V f n := by
  obtain ⟨z,h⟩ := kp_pair H p q
  obtain ⟨f,e⟩ := kp_node_exists H n 3 z
  exact ⟨f,⟨z,e,h⟩,kp_well_and H a.root.1 e h a b⟩

theorem make_iff (a : Well V p n) (b : Well V q n) : ∃f, EqualTruth V n f p q ∧ Well V f n := by
  obtain ⟨i,x⟩ := make_imp H n p q
  obtain ⟨j,y⟩ := make_imp H n q p
  obtain ⟨f,e,w⟩ := make_both H (imp_build H x a b) (imp_build H y b a)
  exact ⟨f,⟨i,j,e,x,y⟩,w⟩

theorem make_ex (s : Check.Succ V n m) (c : FiniteOrd V n) (u : Mem V i n) (w : Well V g m) :
    ∃f, BEx V n f i m g ∧ Well V f n := by
  obtain ⟨r,t⟩ := make_mem H m n i
  obtain ⟨p,e,k⟩ := make_both H (mem_well H t w.root.1 (self_slot s) ((s _).mpr (.inl u))) w
  obtain ⟨f,l⟩ := kp_node_exists H n 4 p
  exact ⟨f,⟨s,p,r,l,e,t⟩,kp_well_ex H c l s k⟩

omit H
variable [Nonempty U] {L : Layer V} {A : Frame L}
variable {v n m k l e P b h q g : Obj V} {σ : ℕ → Obj V}

theorem make_rec (D : Display A) (cv : FiniteOrd (inL V) n) (lv : Graph.OnDomain (inL V) v n)
    (matchV : Truth.Match (inL V) A.c v σ D.env) (s₁ : Check.Succ (inL V) n m)
    (s₂ : Check.Succ (inL V) m k) (s₃ : Check.Succ (inL V) k l) (s₄ : Check.Succ (inL V) l e)
    (lp : Graph.OnDomain (inL V) P m) (low : A.Low q P) (tr : Tree (inL V) b)
    (root : Mem (inL V) q b) (fr : Fresh (inL V) b h n)
    (agree : ∀i, Mem (inL V) i n → i≠h → ∀x, Mem (inL V) x A.c →
      (Graph.Entry (inL V) P i x ↔ Graph.Entry (inL V) v i x))
    (swap : Swap (inL V) m l e q g) : ∃f, RecAt A v n f ∧ Well (inL V) f n := by
  let H := L.H.innerCore
  have slots (i) := lv.domain (matchV i)
  have cm := succ_fin H cv s₁
  have ck := succ_fin H cm s₂
  have cl := succ_fin H ck s₃
  have ce := succ_fin H cl s₄
  have mk := next_slots s₂ (next_slots s₁ slots 5) 6
  have ml := next_slots s₃ mk 7
  have me := next_slots s₄ ml 8
  obtain ⟨o,bo⟩ := build H order_matrix cv (σ ∘ Display.idx)
  obtain ⟨c,bc⟩ := build H cut_matrix cl (update (update (update σ 5 n) 6 m) 7 k)
  obtain ⟨a,ba⟩ := build H (digit_matrix 6 8) ce (update (update (update (update σ 5 n) 6 m) 7 k) 8 l)
  have wo := (interpret H A.row bo cv (fun i => slots (Display.idx i))).1
  have wc := (interpret H A.row bc cl ml).1
  have wa := (interpret H A.row ba ce me).1
  have wg : Well (inL V) g e := by obtain ⟨_,_,_,_,_,_,_,_,t,_⟩ := swap; exact t
  obtain ⟨z,ez,wz⟩ := make_iff H wa wg
  obtain ⟨j,ej⟩ := make_all H s₄ (σ 0) z
  have wj := all_well H ej cl (ml 0) wz
  obtain ⟨r,er,wr⟩ := make_both H wc wj
  have fk := (s₂ _).mpr (.inl ((s₁ _).mpr (.inl (slots 5))))
  obtain ⟨w,ew,ww⟩ := make_ex H s₃ ck fk wr
  obtain ⟨u,eu⟩ := make_all H s₂ (σ 1) w
  have wu := all_well H eu cm ((s₁ _).mpr (.inl (slots 1))) ww
  obtain ⟨s,es,ws⟩ := make_ex H s₁ cv (slots 5) wu
  obtain ⟨f,imp⟩ := make_imp H n o s
  exact ⟨f,⟨D,σ,matchV,m,k,l,e,P,b,h,q,g,o,s,u,w,r,c,j,z,a,lp,low,tr,root,fr,agree,
    swap,imp,bo,ws,es,wu,eu,ww,ew,wr,er,bc,ej,wz,ez,ba⟩,imp_build H imp wo ws⟩

variable {E : L.M} (J : A.Context E) {f : Obj V}

def RecLine (n f : Obj V) := ∀v, Mem (inL V) v A.d → Sub (inL V) J.v v →
    Graph.OnDomain (inL V) v n → RecAt A v n f

theorem rec_true (r : RecLine J n f) : TrueLine (inL V) A.c A.d A.t J.v n f := by
  intro v mv sub fit
  have lv := (fits_iff A.row mv).mp fit
  exact rec_at A (r v mv sub lv) mv lv

theorem rec_prefix (r : RecAt A J.v J.n f) : TrueLine (inL V) A.c A.d A.t J.v J.n f := by
  apply rec_true J
  intro v _ s l
  have e : v=J.v := by
    apply L.H.innerCore.ext
    intro z
    refine ⟨?_,s z⟩
    intro m
    obtain ⟨i,x,mi,a⟩ := l.1 z m
    obtain ⟨y,b,_⟩ := J.len.2 i mi
    obtain rfl := l.single (show Graph.Entry (inL V) v i x from ⟨z,m,a⟩) (s.move b)
    obtain ⟨u,t,p⟩ := b
    exact (L.H.innerCore.same_pair a p).symm ▸ t
  exact e.symm ▸ r

end R5TruthScheme
