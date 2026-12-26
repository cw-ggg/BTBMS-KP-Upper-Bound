import R5TranslateRecBranch

/-! 将目标壳中的矩阵码 g 和使用的展示 D 显式留下，供语法接线核验。 -/
set_option autoImplicit false
namespace R5TranslateRec
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics R5UpperTruth R5TruthScheme
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} {A : Frame L} {G : L.M}
    {D : Display A} (K : Layout D G) {k l e b q g a₀ a₁ : Obj V}

def Shell (k l e g f : Obj V) :=
  let σ := K.σ
  let n := K.J.n
  let m := K.m
  ∃ o s u w r c j z a, Imp (inL V) n f o s ∧
    Build (inL V) n (σ ∘ Display.idx) order o ∧ Well (inL V) s n ∧
    BEx (inL V) n s (σ 5) m u ∧ Well (inL V) u m ∧ BAll (inL V) m u (σ 1) k w ∧
    Well (inL V) w k ∧ BEx (inL V) k w (σ 5) l r ∧ Well (inL V) r l ∧
    Both (inL V) l r c j ∧ Build (inL V) l (update (update (update σ 5 n) 6 m) 7 k) cut c ∧
    BAll (inL V) l j (σ 0) e z ∧ Well (inL V) z e ∧ EqualTruth (inL V) e z a g ∧
    Build (inL V) e (update (update (update (update σ 5 n) 6 m) 7 k) 8 l) (digit 6 8) a

/-- 按 make_rec 的构造保留矩阵、时钟和所用的各个中间元数。 -/
theorem make_shell (s₂ : Check.Succ (inL V) K.m k) (s₃ : Check.Succ (inL V) k l)
    (s₄ : Check.Succ (inL V) l e) (wg : Well (inL V) g e) :
    ∃ f, Shell K k l e g f ∧ Well (inL V) f K.J.n := by
  let n := K.J.n
  let m := K.m
  let cv := K.J.fin
  let s₁ := K.next
  let σ := K.σ
  let H := L.H.innerCore
  have slots (i) := K.J.len.domain (K.bound i)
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
  exact ⟨f,⟨o,s,u,w,r,c,j,z,a,imp,bo,ws,es,wu,eu,ww,ew,wr,er,bc,ej,wz,ez,ba⟩,
    imp_build H imp wo ws⟩

def MatrixAt (k l e q g : Obj V) :=
  Check.Succ (inL V) K.m k ∧ Check.Succ (inL V) k l ∧ Check.Succ (inL V) l e ∧
  A.Low q K.P ∧ Swap (inL V) K.m l e q g ∧
  ∃ pool, Tree (inL V) pool ∧ Mem (inL V) q pool ∧ Fresh (inL V) pool K.h K.J.n

theorem line_of_shell {f : Obj V} (m : MatrixAt K k l e q g) (sh : Shell K k l e g f) :
    RecLine K.J K.J.n f := by
  obtain ⟨s₂,s₃,s₄,low,swap,pool,tr,root,fr⟩ := m
  obtain ⟨o,s,u,w,r,c,j,z,a,rest⟩ := sh
  exact (line_iff K.J).mpr ⟨D,K.σ,K.bound,K.m,k,l,e,K.P,pool,K.h,q,g,o,s,u,w,r,c,j,z,a,
    K.dom,low,tr,root,fr,K.agree,swap,rest⟩

/-- 读历史的三张实际矩阵码及其证书。查询侧末三槽为 G,i,x，外壳侧为 i,G,x。 -/
theorem history : ∃ k l e q g, MatrixAt K k l e q g ∧
    MemAt (inL V) e q l K.m ∧ MemAt (inL V) e g l k := by
  let H := L.H.innerCore
  obtain ⟨k,s,ck⟩ := kp_finite_succ H (succ_fin H K.J.fin K.next)
  obtain ⟨l,u,cl⟩ := kp_finite_succ H ck
  obtain ⟨e,t,ce⟩ := kp_finite_succ H cl
  obtain ⟨b,w,cb⟩ := kp_finite_succ H ce
  obtain ⟨q,p,nq,pq⟩ := make_mem H e l K.m
  obtain ⟨g,r,ng,pg⟩ := make_mem H e l k
  obtain ⟨z,y,nz,pz⟩ := make_mem H b e k
  have ml := (u _).mpr (.inl (self_slot s))
  have me := (t _).mpr (.inl ml)
  have ke := (t _).mpr (.inl (self_slot u))
  have kb := (w _).mpr (.inl ke)
  have idm : Slot (inL V) K.m K.m k := .inr ⟨fun m => H.kp.asymmetric m m,s⟩
  have idl : Slot (inL V) l l e := .inr ⟨fun m => H.kp.asymmetric m m,t⟩
  have moved : Slot (inL V) K.m l e := .inr ⟨H.kp.asymmetric ml,t⟩
  obtain ⟨wq,wz,z₁⟩ := Built.atom H ce cb (self_slot t) me (self_slot w) kb moved idm pq pz
    (.inr ⟨nq,nz⟩)
  obtain ⟨wg,_,z₂⟩ := Built.atom H ce cb (self_slot t) ke (self_slot w) kb idl
    (.inl ⟨self_slot u,rfl⟩) pg pz (.inr ⟨ng,nz⟩)
  obtain ⟨pool,hp⟩ := singleton H q
  have tr : Tree (inL V) pool := by
    intro a m
    obtain rfl := (hp _).mp m
    exact ⟨e,p,ce,.inl ⟨.inr nq,l,K.m,pq,self_slot t,me⟩⟩
  have root := (hp _).mpr rfl
  refine ⟨k,l,e,q,g,⟨s,u,t,⟨K.small,pool,tr,root,?_⟩,⟨k,b,z,s,u,t,w,wq,wg,wz,z₁,z₂⟩,
    pool,tr,root,?_⟩,⟨p,nq,pq⟩,⟨r,ng,pg⟩⟩
  · intro a m j h no
    obtain rfl := (hp _).mp m
    exact (by have : 1=4 := (nq.kp_unique H no).2.1; contradiction)
  intro a m j h no i o pair
  obtain rfl := (hp _).mp m
  rcases no with no|no
  · have := (nq.kp_unique H no).2.1; contradiction
  obtain ⟨_,_,rfl⟩ := nq.kp_unique H no
  obtain ⟨rfl,rfl⟩ := pq.injective pair
  have ne {x y : Obj V} (m : Mem (inL V) y x) : x≠y := by rintro rfl; exact H.kp.asymmetric m m
  have nm := self_slot K.next
  have hm := (K.next _).mpr (.inl K.present)
  exact ⟨ne ((u _).mpr (.inl ((s _).mpr (.inl hm)))),ne ((u _).mpr (.inl ((s _).mpr (.inl nm)))),ne hm,ne nm⟩

def Image (k l e g a₀ a₁ f : Obj V) := ∃ r,
  Shell K k l e g r ∧ Guards (V:=V) K.J.n f a₀ a₁ r

theorem generate (m : MatrixAt K k l e q g) (w₀ : Well (inL V) a₀ K.J.n)
    (w₁ : Well (inL V) a₁ K.J.n) (extra : R5UpperKB.Leaves) :
    ∃ f, Image K k l e g a₀ a₁ f ∧ Guarded K.J K.J.n f ∧ Well (inL V) f K.J.n ∧
      ∃ P : Tape (Obj V), ∃ i, P.Checked (inL V) L.H.natural (Local K.J extra) ∧
        P.At (inL V) L.H.natural i K.J.n f := by
  have wg : Well (inL V) g e := by
    obtain ⟨_,_,_,_,_,_,_,_,t,_⟩ := m.2.2.2.2.1
    exact t
  obtain ⟨r,sh,_⟩ := make_shell K m.1 m.2.1 m.2.2.1 wg
  obtain ⟨f,gs,v,w⟩ := wrap K.J w₀ w₁ ((line_iff K.J).mp (line_of_shell K m sh))
  exact ⟨f,⟨r,sh,gs⟩,v,w,one L.H.innerCore w (ax:=Local K.J extra) (.inr (.inl v))⟩

open GapStudy.ThreeSort GapStudy.RealClock

/-- 不是只用实例真值。矩阵逐个历史、行号和实数，读回源 body 的求值。 -/
def Reads (q : Obj V) (p : Low) (ρ : Env A.B.model) :=
  ∀ (F : A.B.model.F) (i : A.B.model.R) (H : A.B.model.F) (x : A.B.model.R),
    A.eval q K.P H.val.val i.val.val x.val.val ↔
      (GapStudy.RealClock.Syntax.body p).eval
        (((GapStudy.RealClock.Syntax.atRow ρ F i H).bind .real x))

theorem history_reads (m : MatrixAt K k l e q g) (atom : MemAt (inL V) e q l K.m)
    (ρ : Env A.B.model) : Reads K q (.elem 0 0) ρ := by
  intro F i B x
  rw [GapStudy.RealClock.Syntax.body_eval]
  let H := L.H.innerCore
  have mp : Mem (inL V) K.P A.d := by
    obtain ⟨j,c,d,r⟩ := K.small
    exact (A.row.1.1 _).mpr ⟨j,c,d,fun _ _ u => (A.ad _).mpr (.inl (r _ _ u))⟩
  have read {u v z : Obj V} (mu : Mem (inL V) u A.d) (au : Val.Append (inL V) K.P B.val.val u)
      (mv : Mem (inL V) v A.d) (av : Val.Append (inL V) u i.val.val v)
      (mz : Mem (inL V) z A.d) (az : Val.Append (inL V) v x.val.val z) :
      Graph.Entry (inL V) A.t q z ↔ Mem (inL V) x.val.val B.val.val := by
    have lu := kp_push_length H A.row mu K.dom m.1 au
    have lv := kp_push_length H A.row mv lu m.2.1 av
    have lz := kp_push_length H A.row mz lv m.2.2.1 az
    exact (memAt_iff H A.row atom mz lz ((az.kp_entry H lv).mpr (.inr ⟨rfl,rfl⟩))
      ((app_sub az).move ((app_sub av).move ((au.kp_entry H K.dom).mpr (.inr ⟨rfl,rfl⟩))))).2
  constructor
  · rintro ⟨_,_,_,_,_,mu,au,_,mv,av,_,mz,az,t⟩
    exact (read mu au mv av mz az).mp t
  intro hx
  obtain ⟨u,mu,au⟩ := A.row.1.2.2 _ mp _ (A.inside B.val)
  obtain ⟨v,mv,av⟩ := A.row.1.2.2 _ mu _ (A.inside i.val)
  obtain ⟨z,mz,az⟩ := A.row.1.2.2 _ mv _ (A.inside x.val)
  exact ⟨mp,A.inside i.val,A.inside x.val,A.inside B.val,u,mu,au,v,mv,av,z,mz,az,
    (read mu au mv av mz az).mpr hx⟩

local instance hasM : Nonempty L.M := ⟨L.numObj⟩

theorem solve {p : Low} {ρ : Env A.B.model} (m : MatrixAt K k l e q g)
    (read : Reads K q p ρ) (di : D.I=ρ.f 0) (de : D.E=ρ.f 1) :
    (GapStudy.RealClock.Syntax.axiomFor p).eval ρ := by
  rw [GapStudy.RealClock.Syntax.axiom_eval A.B.ground,←di,←de]
  intro _ _ clock
  obtain ⟨F,_,rows⟩ := A.recursion m.2.2.2.1 D.I D.E clock
  refine ⟨F,?_⟩
  intro i hi
  obtain ⟨B,past,answer⟩ := rows i hi
  exact ⟨B,past,fun x => (answer x).trans ((read F i B x).trans
    (GapStudy.RealClock.Syntax.body_eval p ρ F i B x))⟩

end
end R5TranslateRec
