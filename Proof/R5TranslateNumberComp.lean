import R5TranslateNumberLaws
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateNumber
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslateVerified
open R5TranslateEnd (mark digits)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
  [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
  {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
open OneY.PairPTO.ACA.Second
open R5TranslatePool (Diagram AtomRule)
open R5UpperChecker (checker)
open R5TranslateRows (Decoder)
open R5AdmissibleSemantics (fits_iff TrueLine imp_iff)
open Truth BoundedDef
variable {R J} {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {p q n x y : N L} {σ ρ : Env L} {v f : Obj V} {a : Env L → Prop}
    (D : Decoder R Q.d Y Q.I)

def At (J : F.Context G) (Q : Diagram R A) (p n : N L) (σ ρ : Env L) (v : Obj V) :=
  ∃ b l e f, State R J b l e p n σ ρ v ∧ Q.I (out R e p) n.val σ f

include D

theorem At.not (z : At J Q (neg R p) n σ ρ v) : At J Q p n σ ρ v := by
  obtain ⟨b,l,e,_,z,i⟩ := z
  have h := z.toCall.node
  simp [Node,neg,R.left_pair,R.right_pair,(digits R).eq_iff] at h
  obtain ⟨_,s,d,_,o⟩ := h
  have u := (R5TranslateRows.children z.tree).1 (R.left_pair _ _)
  rw [neg,R.right_pair] at u
  erw [o] at i
  obtain ⟨_,_,j⟩ := D.neg i
  exact ⟨b,l,e,_,z.down u s d.ge,j⟩

theorem At.right (z : At J Q (Con R p q) n σ ρ v) : At J Q q n σ ρ v := by
  obtain ⟨b,l,e,_,z,i⟩ := z
  have h := z.toCall.node
  simp [Node,Con,R.left_pair,R.right_pair,(digits R).eq_iff] at h
  obtain ⟨_,_,t,d,_,o⟩ := h
  have j := (R5TranslateRows.children z.tree).2.1 (R.left_pair _ _)
  simp only [Con,R.left_pair,R.right_pair] at j
  erw [o] at i
  obtain ⟨_,_,_,_,_,_,k⟩ := D.and i
  exact ⟨b,l,e,_,z.down j.2 t (max_bounds d).2,k⟩

theorem At.bind {s : Bool} (z : At J Q (ex R (R5TranslateRows.tag s) x p) n σ ρ v) :
    ∃ b l e f τ, Q.I (out R e p) (R.S n).val τ f ∧
      ∀ w y, Mem (inL V) w F.d → Val.Append (inL V) v y w →
        State R J b l e p (R.S n) τ (push ρ s x y) w := by
  obtain ⟨b,l,e,_,z,i⟩ := z
  obtain ⟨child,d⟩ := quant_data z.toCall
  rw [d.2.2.2.2] at i
  obtain ⟨_,_,j⟩ := D.neg i
  obtain ⟨_,k,_⟩ := D.gen false j
  obtain ⟨_,_,_,ic,_⟩ := D.imp k
  obtain ⟨_,_,ib⟩ := D.neg ic
  exact ⟨b,l,_,_,_,ib,fun _ _ m u => z.bind child d m u⟩

omit D [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem separate {g : Obj V} (m : Mem (inL V) v F.d) (a : Obj V → Prop)
    (test : ∀ w x, Mem (inL V) w F.d → Val.Append (inL V) v x w →
      (Graph.Entry (inL V) F.t g w ↔ a x)) : ∃ Z, Mem (inL V) Z F.B.D.val ∧
      ∀ x, Mem (inL V) x L.H.natural → (Mem (inL V) x Z ↔ a x) := by
  letI : Nonempty (Obj V) := ⟨v⟩
  let H := L.H.innerCore
  obtain ⟨C,safe,ω,ha,hd,_⟩ := H.ready F.c F.d F.t
  obtain ⟨Z,e⟩ := H.kp.separate L.H.natural (P:=fun x => ∃ w, Mem (inL V) w F.d ∧
    TestAppend (inL V) C v x w ∧ Graph.Entry (inL V) F.t g w) (by kp_form)
  refine ⟨Z,(F.shared _).mpr (fun _ u => ((e _).mp u).1),fun x hx => ?_⟩
  have mx := F.trans _ (F.inside L.numObj) _ hx
  have ok {w} (mw : Mem (inL V) w F.d) := test_append H safe.1 ω (safe.1 _ hd _ m)
    (safe.1 _ ha _ mx) (safe.1 _ hd _ mw)
  rw [e,and_iff_right hx]
  constructor
  · rintro ⟨w,mw,t,r⟩; exact (test w x mw ((ok mw).mp t)).mp r
  intro h
  obtain ⟨w,mw,t⟩ := F.row.1.2.2 _ m _ mx
  exact ⟨w,mw,(ok mw).mpr t,(test _ _ mw t).mpr h⟩

def equiv (R : RawModel (E L)) (a p : N L) := Con R (imp R a p) (imp R p a)
def schema (R : RawModel (E L)) (x y p : N L) := ex R 6 y (gen R 5 x (equiv R (member R x y) p))

theorem iff_reads (tags : Tags R J A) (r : Reads J Q p a) :
    Reads J Q (equiv R (member R x y) p) (fun ρ => Mem (inL V) (ρ false x) (ρ true y) ↔ a ρ) := by
  have s : Reads J Q (member R x y) _ := mem tags
  have j : Reads J Q _ _ := both D (nt D (both D s (nt D r))) (nt D (both D r (nt D s)))
  intro _ _ _ _ _ _ _ _ b i
  exact (j b i).trans (by simp only [not_and,not_not]; exact iff_iff_implies_and_implies.symm)

def Independent (y : N L) (a : Env L → Prop) := ∀ ρ x Z W t,
  a (push (push ρ true y Z) false x t) ↔ a (push (push ρ true y W) false x t)

theorem matrix_set (r : Reads J Q p a) (free : Independent y a)
    (tags : Tags R J A) (z : At J Q (schema R x y p) n σ ρ v) :
    ∃ Z, Mem (inL V) Z F.B.D.val ∧ ∀ t, Mem (inL V) t L.H.natural →
      (Mem (inL V) t Z ↔ a (push (push ρ true y Z) false x t)) := by
  let e := equiv R (member R x y) p
  obtain ⟨E,_,empty⟩ := L.H.same_numbers.1.1
  obtain ⟨b,l,u,g,τ,i,h⟩ := At.bind D (s:=true) (p:=gen R 5 x e) z
  have mv : Mem (inL V) v F.d := by obtain ⟨_,_,_,_,a,_⟩ := z; exact a.mv
  have me : Mem (inL V) E F.B.D.val := (F.shared _).mpr (fun t m => (empty t m).elim)
  obtain ⟨w,mw,ap⟩ := F.row.1.2.2 _ mv _ (F.trans _ (F.inside F.B.D) _ me)
  have g' : At J Q (gen R 5 x e) (R.S n) τ (push ρ true y E) w := ⟨b,l,u,g,h w E mw ap,i⟩
  obtain ⟨_,_,_,f,_,im,step⟩ := At.bind D (s:=false) (p:=neg R e) (At.not D g')
  have d : Reads J Q _ _ := nt D (iff_reads D (x:=x) (y:=y) tags r)
  obtain ⟨Z,mz,t⟩ := separate (g:=f) mw (fun t => a (push (push ρ true y E) false x t))
    (fun w t m k => (d (step w t m k) im).trans (by simp [push,empty]))
  exact ⟨Z,mz,fun x' hx' => (t x' hx').trans (free ρ x E Z x')⟩

theorem comp_line (tags : Tags R J A) (r : Reads J Q p a) (free : Independent y a)
    (link : Linked R (schema R x y p) q) (i : Q.I q n.val σ f) :
    TrueLine (inL V) F.c F.d F.t J.v n.val f := by
  intro v mv sv fit
  obtain ⟨_,tree,span,forest,addr,_,_,rfl⟩ := link
  obtain ⟨g,t,ig,it,im⟩ := D.imp i
  let u := startAt R (dep R (schema R x y p))
  have points (s j) : ∃ y, Graph.Entry (inL V) v (σ false (dst R s u j)) y := by
    obtain ⟨y,_,k⟩ := fit.1 _ (Q.layout.slots i _ _)
    exact ⟨y,k⟩
  choose ρ val using points
  apply (imp_iff L.H.innerCore F.row im (D.well ig) (D.well it) mv fit).mpr
  intro _
  have state : State R J (R.S (schema R x y p)) (R.S (cap R u (schema R x y p)))
      u (schema R x y p) n σ ρ v := by
    refine ⟨⟨tree,grow R _,span,forest⟩,?_,fun s j _ => val s j,mv,sv,(fits_iff F.row mv).mp fit⟩
    intro s j l
    cases s
    · exact above R addr j l
    unfold u; rw [(addr.2 j l).2.1]; exact (above R addr j l).trans (grow R _)
  obtain ⟨Z,mz,tz⟩ := matrix_set D r free tags (x:=x) ⟨_,_,_,_,state,it⟩
  have d : Reads J Q _ _ := nt D (iff_reads D (x:=x) (y:=y) tags r)
  have a' : Reads J Q _ _ := nt D (bind D tags false (x:=x) d)
  apply (bind D tags true (x:=y) a' state it).mpr
  refine ⟨Z,mz,?_⟩
  rintro ⟨x',mx,h⟩
  apply h
  simpa only [push,and_self,↓reduceIte,Bool.true_eq_false,false_and] using tz x' mx

end
end R5TranslateNumber
