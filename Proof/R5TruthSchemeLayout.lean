import R5TruthSchemeMake

/-! 在 Context 原有常量之外同时放置时钟域、时钟图和实数配对的两个投影。 -/
set_option autoImplicit false
namespace R5TruthScheme
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth R5AdmissibleSemantics R5UpperTruth
open R5AdmissibleModel
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V} {A : Frame L}

structure Layout (D : Display A) (E : L.M) where
  J : A.Context E
  σ : ℕ → Obj V
  bound : Truth.Match (inL V) A.c J.v σ D.env
  P : Obj V
  h : Obj V
  present : Mem (inL V) h J.n
  m : Obj V
  next : Check.Succ (inL V) J.n m
  small : Val.FunctionTo (inL V) L.c P
  dom : Graph.OnDomain (inL V) P m
  agree : ∀i, Mem (inL V) i J.n → i≠h → ∀x, Mem (inL V) x A.c →
      (Graph.Entry (inL V) P i x ↔ Graph.Entry (inL V) J.v i x)

theorem layout (D : Display A) (E : L.M) : Nonempty (Layout D E) := by
  obtain ⟨l,r,p⟩ := A.projections
  obtain ⟨R,_,_,dis,_⟩ := A.ranked
  let H := L.H.innerCore
  obtain ⟨_,d,t,row,_⟩ := L.checked_in_L
  let val : ℕ → L.M
    | 0 => L.numObj
    | 1 => A.B.D
    | 2 => l
    | 3 => r
    | 4 => E
    | 5 => R
    | 6 => A.W.val
    | 7 => D.I.val
    | 8 => D.P
    | 9 => D.Q
    | _ => D.O
  obtain ⟨u,j,mu,gu,fin,s,h⟩ := H.place row (fun i => some (val i)) 11
  have outer : Mem (inL V) u A.d := by
    obtain ⟨k,c,g,rng⟩ := (row.1.1 _).mp mu
    exact (A.row.1.1 _).mpr ⟨k,c,g,fun _ _ e => (A.ad _).mpr (.inl (rng _ _ e))⟩
  obtain ⟨v,mv,ap⟩ := A.row.1.2.2 u outer _ (fam A).property
  obtain ⟨n,sn,fn⟩ := kp_finite_succ H fin
  have lv := kp_push_length H A.row mv gu sn ap
  let idx := fun i : ℕ => if i<6 then i else 6
  let σ := fun i => if i=6 then j else s (idx i)
  let ρ := fun i => if i=6 then fam A else emb A (val (idx i))
  have slot (i) (mi : i<11) : Graph.Entry (inL V) v (s i) (val i).val :=
    (app_sub ap).move (h i mi _ rfl).2
  have last : Graph.Entry (inL V) v j (fam A).val := (ap.kp_entry H gu).mpr (.inr ⟨rfl,rfl⟩)
  have g (i : ℕ) : Graph.Entry (inL V) v (σ i) (ρ i).val := by
    by_cases eq : i=6
    · subst i; exact last
    simp only [σ,ρ,eq,if_false]
    exact slot (idx i) (by unfold idx; split <;> omega)
  let J : A.Context E := ⟨l,r,R,p,dis,v,n,σ,ρ,mv,lv,fn,fun i => lv.domain (g i),g,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  let τ := fun i : ℕ => match i with
    | 0 => s 1
    | 1 => s 7
    | 2 => s 8
    | 3 => s 9
    | 4 => s 10
    | _ => j
  obtain ⟨m,sm,_⟩ := kp_finite_succ H fn
  obtain ⟨u',a,e⟩ := row.1.2.2 u mu _ L.numObj.property
  obtain ⟨P,b,c⟩ := row.1.2.2 u' a _ L.numObj.property
  have lu := kp_push_length H row a gu sn e
  refine ⟨⟨J,τ,?_,P,j,self_slot sn,m,sm,(row.1.1 _).mp b,kp_push_length H row b lu sm c,?_⟩⟩
  · intro i
    match i with
    | 0 => exact slot 1 (by decide)
    | 1 => exact slot 7 (by decide)
    | 2 => exact slot 8 (by decide)
    | 3 => exact slot 9 (by decide)
    | 4 => exact slot 10 (by decide)
    | _+5 => exact last
  intro i mi ij x _
  have m : Mem (inL V) i n := mi
  have ne : i≠n := by rintro rfl; exact H.kp.asymmetric m m
  change Graph.Entry (inL V) P i x ↔ Graph.Entry (inL V) v i x
  rw [c.kp_entry H lu,e.kp_entry H gu,ap.kp_entry H gu]
  simp only [ij,ne,false_and,or_false]

variable {D : Display A} {E : L.M}

theorem Layout.produce (K : Layout D E) {k l e b q g : Obj V}
    (s₂ : Check.Succ (inL V) K.m k) (s₃ : Check.Succ (inL V) k l) (s₄ : Check.Succ (inL V) l e)
    (low : A.Low q K.P) (tr : Tree (inL V) b) (root : Mem (inL V) q b)
    (fr : Fresh (inL V) b K.h K.J.n) (swap : Swap (inL V) K.m l e q g) :
    ∃f, RecAt A K.J.v K.J.n f ∧ Well (inL V) f K.J.n ∧
      TrueLine (inL V) A.c A.d A.t K.J.v K.J.n f := by
  obtain ⟨f,r,w⟩ := make_rec D K.J.fin K.J.len K.bound K.next s₂ s₃ s₄ K.dom low tr root fr K.agree swap
  exact ⟨f,r,w,rec_prefix K.J r⟩

/-- 原低型矩阵 `.elem 0 0`，即查询实数属于严格过去。 -/
theorem Layout.history (K : Layout D E) : ∃f, RecAt A K.J.v K.J.n f ∧ Well (inL V) f K.J.n ∧
    TrueLine (inL V) A.c A.d A.t K.J.v K.J.n f := by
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
  refine K.produce s u t ⟨K.small,pool,tr,root,?_⟩ tr root ?_ ⟨k,b,z,s,u,t,w,wq,wg,wz,z₁,z₂⟩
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
end
end R5TruthScheme
