import R5TruthScheme

/-! 在任意内部有限的小参数列后追加公共常量。每张已有展示图使用同一赋值和参数列。 -/
set_option autoImplicit false
namespace R5TranslateRec
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics R5UpperTruth R5TruthScheme
noncomputable section
variable {U : Type} {V : Relation U} {a d t u n : U}

theorem extend (H : Core V) (row : RowTest V a d t) (mu : Mem V u d)
    (gu : Graph.OnDomain V u n) (fin : FiniteOrd V n) (val : ℕ → Inside V a) (k : ℕ) :
    ∃ v m, Mem V v d ∧ Graph.OnDomain V v m ∧ FiniteOrd V m ∧ Sub V u v ∧
      ∃ s : ℕ → U, ∀ i, i < k → Graph.Entry V v (s i) (val i).val := by
  induction k with
  | zero => exact ⟨u,n,mu,gu,fin,fun _ h => h,fun _ => n,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨v,m,mv,gv,fm,sub,s,atS⟩ := ih
    obtain ⟨w,mw,ap⟩ := row.1.2.2 _ mv _ (val k).property
    obtain ⟨j,sj,fj⟩ := kp_finite_succ H fm
    refine ⟨w,j,mw,kp_push_length H row mw gv sj ap,fj,fun _ h => app_sub ap _ (sub _ h),
      update s k m,?_⟩
    intro i hi
    by_cases h : i = k
    · subst i
      rw [update_self]
      exact (ap.kp_entry H gv).mpr (.inr ⟨rfl,rfl⟩)
    rw [update_of_ne h]
    exact (app_sub ap).move (atS i (by omega))

variable [Nonempty U] {L : Layer V} {A : Frame L} {G : L.M} {z₀ : Obj V}

def Stored (u : Obj V) (x : L.M) := ∃ i, Graph.Entry (inL V) u i x.val

def Available (u : Obj V) (D : Display A) :=
  Stored u D.I.val ∧ Stored u D.P ∧ Stored u D.Q ∧ Stored u D.O

/-- 族域只出现于新末槽，既有小参数列可以有非标准长度。 -/
theorem prepare (J : A.Context G) (small : Val.FunctionTo (inL V) L.c z₀) :
    ∃ K : A.Context G, K.l=J.l ∧ K.r=J.r ∧ K.R=J.R ∧ Sub (inL V) z₀ K.v ∧
      ∃ p h, ∀ D : Display A, Available z₀ D →
        ∃ B : Layout D G, B.J=K ∧ B.P=p ∧ B.h=h := by
  let H := L.H.innerCore
  obtain ⟨_,d,t,row,_⟩ := L.checked_in_L
  have mz := (row.1.1 _).mpr small
  obtain ⟨n₀,f₀,g₀,_⟩ := small
  let val : ℕ → L.M
    | 0 => L.numObj
    | 1 => A.B.D
    | 2 => J.l
    | 3 => J.r
    | 4 => G
    | 5 => J.R
    | _ => A.W.val
  obtain ⟨u,j,mu,gu,fin,sub,s,hs⟩ := extend H row mz g₀ f₀ val 7
  have outer : Mem (inL V) u A.d := by
    obtain ⟨k,c,g,rng⟩ := (row.1.1 _).mp mu
    exact (A.row.1.1 _).mpr ⟨k,c,g,fun _ _ e => (A.ad _).mpr (.inl (rng _ _ e))⟩
  obtain ⟨v,mv,ap⟩ := A.row.1.2.2 u outer _ (fam A).property
  obtain ⟨n,sn,fn⟩ := kp_finite_succ H fin
  have lv := kp_push_length H A.row mv gu sn ap
  let idx := fun i : ℕ => if i<6 then i else 6
  let σ := fun i => if i=6 then j else s (idx i)
  let ρ := fun i => if i=6 then fam A else emb A (val (idx i))
  have slot (i) (mi : i<7) : Graph.Entry (inL V) v (s i) (val i).val :=
    (app_sub ap).move (hs i mi)
  have last : Graph.Entry (inL V) v j (fam A).val := (ap.kp_entry H gu).mpr (.inr ⟨rfl,rfl⟩)
  have g (i : ℕ) : Graph.Entry (inL V) v (σ i) (ρ i).val := by
    by_cases eq : i=6
    · subst i; exact last
    simp only [σ,ρ,eq,if_false]
    exact slot (idx i) (by unfold idx; split <;> omega)
  let K : A.Context G := ⟨J.l,J.r,J.R,J.proj,J.display,v,n,σ,ρ,mv,lv,fn,fun i => lv.domain (g i),g,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨m,sm,_⟩ := kp_finite_succ H fn
  obtain ⟨u',a,e⟩ := row.1.2.2 u mu _ L.numObj.property
  obtain ⟨P,b,c⟩ := row.1.2.2 u' a _ L.numObj.property
  have lu := kp_push_length H row a gu sn e
  have sub' : Sub (inL V) z₀ v := fun _ e => app_sub ap _ (sub _ e)
  refine ⟨K,rfl,rfl,rfl,sub',P,j,?_⟩
  rintro D ⟨⟨i,di⟩,⟨p,dp⟩,⟨q,dq⟩,⟨o,do'⟩⟩
  let τ : ℕ → Obj V
    | 0 => s 1
    | 1 => i
    | 2 => p
    | 3 => q
    | 4 => o
    | _ => j
  refine ⟨⟨K,τ,?_,P,j,self_slot sn,m,sm,(row.1.1 _).mp b,kp_push_length H row b lu sm c,?_⟩,
    rfl,rfl,rfl⟩
  · intro z
    match z with
    | 0 => exact slot 1 (by decide)
    | 1 => exact sub'.move di
    | 2 => exact sub'.move dp
    | 3 => exact sub'.move dq
    | 4 => exact sub'.move do'
    | _+5 => exact last
  intro i mi ij x _
  have m : Mem (inL V) i n := mi
  have ne : i≠n := by rintro rfl; exact H.kp.asymmetric m m
  change Graph.Entry (inL V) P i x ↔ Graph.Entry (inL V) v i x
  rw [c.kp_entry H lu,e.kp_entry H gu,ap.kp_entry H gu]
  simp only [ij,ne,false_and,or_false]

/-- 对外部有限多个时钟无需预先给参数列。 -/
theorem pack (J : A.Context G) (D : ℕ → Display A) (count : ℕ) :
    ∃ K : A.Context G, K.l=J.l ∧ K.r=J.r ∧ K.R=J.R ∧
      ∃ p h, ∀ i, i<count → ∃ B : Layout (D i) G, B.J=K ∧ B.P=p ∧ B.h=h := by
  obtain ⟨_,_,_,row,_⟩ := L.checked_in_L
  let val (i : ℕ) : L.M :=
    let b := D (i/4)
    if i%4=0 then b.I.val else if i%4=1 then b.P else if i%4=2 then b.Q else b.O
  obtain ⟨u,_,mu,_,_,s,slot⟩ := L.H.innerCore.place row (fun i => some (val i)) (4*count)
  obtain ⟨K,l,r,t,_,p,h,avail⟩ := prepare J ((row.1.1 _).mp mu)
  refine ⟨K,l,r,t,p,h,?_⟩
  intro i hi
  have atSlot (j : ℕ) (hj : j<4) : Stored u (val (4*i+j)) :=
    ⟨s (4*i+j),(slot (4*i+j) (by omega) _ rfl).2⟩
  apply avail
  have eq (j : ℕ) (hj : j<4) : (4*i+j)/4=i ∧ (4*i+j)%4=j := by omega
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [val,(eq 0 (by decide)).1,(eq 0 (by decide)).2,if_true] using atSlot 0 (by decide)
  · simpa [val,(eq 1 (by decide)).1,(eq 1 (by decide)).2] using atSlot 1 (by decide)
  · simpa [val,(eq 2 (by decide)).1,(eq 2 (by decide)).2] using atSlot 2 (by decide)
  · simpa [val,(eq 3 (by decide)).1,(eq 3 (by decide)).2] using atSlot 3 (by decide)

theorem rigid (J : A.Context G) {v : Obj V} (s : Sub (inL V) J.v v)
    (l : Graph.OnDomain (inL V) v J.n) : v=J.v := by
  apply L.H.innerCore.ext
  intro z
  refine ⟨?_,s z⟩
  intro m
  obtain ⟨i,x,mi,a⟩ := l.1 z m
  obtain ⟨y,b,_⟩ := J.len.2 i mi
  obtain rfl := l.single (show Graph.Entry (inL V) v i x from ⟨z,m,a⟩) (s.move b)
  obtain ⟨w,t,p⟩ := b
  exact (L.H.innerCore.same_pair a p).symm ▸ t

theorem line_iff (J : A.Context G) {f : Obj V} :
    RecLine J J.n f ↔ RecAt A J.v J.n f := by
  refine ⟨fun h => h _ J.mv (fun _ m => m) J.len,?_⟩
  intro h v _ s l
  rwa [rigid J s l]

end
end R5TranslateRec
