import R5TranslateFixedPrefix

/-! 在实际赋值安装任意燃料的槽图。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateFixed
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin BoundedDef Parse Truth
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5AdmissibleSemantics
open R5TranslateImp
open R5TranslateNumber (Fuel runAt AtomAt Tags)
open R5TranslateAtoms (Within basics bound)
open R5TranslateRows (add plus_step plus_zero)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
open R5TranslatePool (AtomRule entries Routes Single Supplies entry_single small)
open R5TranslateShifts (Templates entries_templates)
open R5TranslateEnd (mark)

variable (C : Machine.Parts R5UpperChecker.checker)

def Bank (o b : N L) := ∀k, k<b → ∃g : F.C,
    Graph.Entry (inL V) J.v (add R o k).val g.val ∧
    ∀x y : F.C, Graph.Entry (inL V) g.val x.val y.val ↔ runAt C k x.val y.val

theorem bank (b : N L) : ∃ W : F.Context G, Sub (inL V) J.v W.v ∧ W.σ=J.σ ∧ W.ρ=J.ρ ∧
    W.l=J.l ∧ W.r=J.r ∧ W.R=J.R ∧ W.n=(add R (R5TranslateRows.arity J) b).val ∧
    Bank W R C (R5TranslateRows.arity J) b := by
  obtain ⟨D,c⟩ := exists_correct J R C
  obtain ⟨v,mv,sv,⟨n,mn,u,d⟩,t⟩ := fill c b
  have len := (fits_iff F.row mv).mp d
  let W : F.Context G := ⟨J.l,J.r,J.R,J.proj,J.display,v,n,J.σ,J.ρ,mv,len,
    fun x m => L.H.same_numbers.2 x m _ mn,fun i => len.domain (sv.move (J.fit i)),
    fun i => sv.move (J.fit i),J.numbers,J.reals,J.first,J.second,J.edge,J.rel,J.families,J.fixed⟩
  refine ⟨W,sv,rfl,rfl,rfl,rfl,rfl,congrArg Subtype.val ((c.pos b ⟨n,mn⟩).mp u),?_⟩
  intro k l
  obtain ⟨i,mi,p,g,mg,r,z⟩ := t _ ((order L R _ _).mp l)
  have eq : i=(add R (R5TranslateRows.arity J) k).val := congrArg Subtype.val ((c.pos k ⟨i,mi⟩).mp p)
  subst i
  refine ⟨⟨g,mg⟩,r,fun x y => (z _ x.property _ y.property).trans ?_⟩
  constructor
  · rintro ⟨a,h,q⟩
    exact ⟨⟨_,a⟩,⟨_,h⟩,rfl,rfl,(c.run k ⟨_,a⟩ ⟨_,h⟩).mp q⟩
  rintro ⟨a,h,j,w,q⟩
  rw [← j,← w]
  exact ⟨a.property,h.property,(c.run k _ _).mpr q⟩

structure Routing (b : N L) (r : Obj V) : Prop where
  inside : ∀a i, Graph.Entry (inL V) r a i → Mem (inL V) i J.n
  one : ∀a i j, Graph.Entry (inL V) r a i → Graph.Entry (inL V) r a j → i=j
  total : Routes L J.n r
  program : ∀k, k<b → ∃i, Graph.Entry (inL V) r (mark R k).val i ∧ ∃g : F.C,
    Graph.Entry (inL V) J.v i g.val ∧
    ∀x y : F.C, Graph.Entry (inL V) g.val x.val y.val ↔ runAt C k x.val y.val

variable {J R C} {o b : N L}

theorem route (t : Bank J R C o b) (z : R.zero < b) : ∃r, Routing J R C b r := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨g,c⟩ := slice L R Raw.PR.id.right.succ.succ.succ.succ.succ o
  obtain ⟨d,u⟩ := slice L R (R5TranslateRows.pr_add Raw.PR.id.left Raw.PR.id.right) o
  have tag : R5UpperTranslation.GraphOf L (mark R) g := by
    intro i x
    simpa only [mark,R.right_pair] using c i x
  have pos : R5UpperTranslation.GraphOf L (add R o) d := by
    intro i x
    simpa only [R.left_pair,R.right_pair] using u i x
  let seen := fun a => ∃k, Mem (inL V) k b.val ∧ Graph.Entry (inL V) g k a
  let atSlot := fun a i => (∃k, Mem (inL V) k b.val ∧ Graph.Entry (inL V) g k a ∧
    Graph.Entry (inL V) d k i) ∨ (¬seen a ∧ i=o.val)
  obtain ⟨r,h⟩ := L.H.class_kp.relation L.H.natural J.n (R:=atSlot)
    (D1.bounded (by unfold atSlot seen; kp_form))
  have mem (k) (l : k<b) : Mem (inL V) (add R o k).val J.n := by
    obtain ⟨_,q,_⟩ := t k l
    exact J.len.domain q
  have get (k) (l : k<b) : Graph.Entry (inL V) r (mark R k).val (add R o k).val :=
    (h _ _).mpr ⟨(mark R k).property,mem k l,.inl ⟨_,(order L R _ _).mp l,
      (tag _ _).mpr rfl,(pos _ _).mpr rfl⟩⟩
  let numOf := fun k (m : Mem (inL V) k b.val) => (⟨k,L.H.innerCore.ord.1 _ b.property _ m⟩ : N L)
  refine ⟨r,fun _ _ e => ((h _ _).mp e).2.1,?_,?_,fun k l => ⟨_,get k l,t k l⟩⟩
  · intro a i j v w
    obtain ⟨ma,mi,s⟩ := (h _ _).mp v
    obtain ⟨_,mj,y⟩ := (h _ _).mp w
    rcases s with ⟨k,m,p,q⟩|⟨n,f⟩ <;> rcases y with ⟨l,u',x,y⟩|⟨n',f'⟩
    · have eq := ((tag (numOf k m) ⟨a,ma⟩).mp p).symm.trans ((tag (numOf l u') ⟨a,ma⟩).mp x)
      have e : numOf k m = numOf l u' := by simpa only [mark,R.succ_injective.eq_iff] using eq
      have i' := (pos (numOf k m) ⟨i,small L J.fin mi⟩).mp q
      rw [e] at i'
      exact congrArg Subtype.val (i'.trans ((pos (numOf l u') ⟨j,small L J.fin mj⟩).mp y).symm)
    · exact (n' ⟨k,m,p⟩).elim
    · exact (n ⟨l,u',x⟩).elim
    exact f.trans f'.symm
  intro a ma
  by_cases s : seen a
  · obtain ⟨k,m,v⟩ := s
    have l := (order L R (numOf k m) b).mpr m
    have eq : a=(mark R (numOf k m)).val := congrArg Subtype.val ((tag _ ⟨a,ma⟩).mp v)
    rw [eq]
    exact ⟨_,mem _ l,get _ l⟩
  have m := mem R.zero z
  rw [plus_zero] at m
  exact ⟨_,m,(h _ _).mpr ⟨ma,m,.inr ⟨s,rfl⟩⟩⟩

variable {r : Obj V}

theorem Routing.rules (p : Routing J R C b r) : Templates (entries L r) J.n ∧
    Single (entries L r) ∧ Supplies (entries L r) J.n L :=
  ⟨entries_templates p.inside p.one,entry_single L (fun {_ _ _} => p.one _ _ _),p.total.supply⟩

theorem Routing.extend {W : F.Context G} (p : Routing J R C b r) (s : Sub (inL V) J.v W.v) :
    Routing W R C b r := by
  have m : Sub (inL V) J.n W.n := by
    intro x z
    obtain ⟨y,t,_⟩ := J.len.2 _ z
    exact W.len.domain (s.move t)
  refine ⟨fun _ _ l => m _ (p.inside _ _ l),p.one,?_,?_⟩
  · intro a u
    obtain ⟨x,z,t⟩ := p.total a u
    exact ⟨x,m _ z,t⟩
  intro a l
  obtain ⟨x,t,g,w,y⟩ := p.program a l
  exact ⟨x,t,g,s.move w,y⟩

variable (R J C)

theorem allocate (h extra : N L) : ∃W : F.Context G, Sub (inL V) J.v W.v ∧ W.σ=J.σ ∧
    W.l=J.l ∧ W.r=J.r ∧ W.R=J.R ∧ ∃b r, extra<b ∧ num R basics<b ∧ Within R h b ∧ Routing W R C b r := by
  obtain ⟨a,m,u⟩ := bound R h (max extra (num R basics))
  obtain ⟨W,s,t,_,l,r,g,_,y⟩ := bank J R C a
  have v := (le_max_left _ _).trans_lt m
  obtain ⟨q,p⟩ := route y (lt_of_le_of_lt (by rw [R.z]; exact R.M.zero _) v)
  exact ⟨W,s,t,l,r,g,a,q,v,(le_max_right _ _).trans_lt m,u,p⟩

variable {R J C} {k d e : N L}
open R5TranslatePool (names)
open R5TranslateEnd (env labels)
open R5TranslateSymbols (Named ruleFor Compatible recover_atom elsewhere)
theorem Routing.read (p : Routing J R C b r) (l : k<b) : AtomAt J (entries L r) (mark R k) (runAt C k) := by
  rintro n i j f v x y ⟨s,_,z,_,t⟩ mv sub len a h
  obtain ⟨s',q,g,w,u⟩ := p.program k l
  obtain rfl := p.one _ _ _ z q
  let X : F.C := ⟨x,R5TranslateAtoms.inside mv len a⟩
  let Y : F.C := ⟨y,R5TranslateAtoms.inside mv len h⟩
  let ρ : ℕ → F.C := fun k => if k=0 then g else if k=1 then X else Y
  have fit : Truth.Match (inL V) F.c v (names s i j) ρ := by
    intro k
    unfold names ρ
    split
    · exact sub.move w
    split
    · exact a
    exact h
  obtain ⟨_,fn,ll,_⟩ := (F.row.1.1 _).mp mv
  obtain rfl := L.H.innerCore.same_length len ll
  have read := R5UpperTruth.interpret L.H.innerCore F.row t fn (fun j => len.domain (fit j))
  refine (read.2 v mv len ρ fit).trans ?_
  rw [EdgeCode.Sat,Graph.entry_real]
  exact (F.passage.entry g X Y).trans (u X Y)

variable {A : AtomRule (inL V)}

theorem catalogue_read (co : Compatible R J d e) (g : Graphs J (tests (Fuel C) d e)) (j : ℕ) :
    AtomAt J (ruleFor J R A d e) (env R d e j) (labels F (tests (Fuel C) d e) j) := by
  intro n i m f v x y a mv sub len h w
  exact (atom_iff J g (recover_atom J R A co a) mv sub len
    (x:=⟨x,R5TranslateAtoms.inside mv len h⟩) (y:=⟨y,R5TranslateAtoms.inside mv len w⟩) h w).2

theorem program_read (sp : Spec R C) (co : Compatible R J d e) (g : Graphs J (tests (Fuel C) d e))
    (other : ¬Named (env R d e) 9 (mark R k).val → AtomAt J A (mark R k) (runAt C k)) :
    AtomAt J (ruleFor J R A d e) (mark R k) (runAt C k) := by
  intro n i₀ j₀ f s x₀ y₀ a
  by_cases h : Named (env R d e) 9 (mark R k).val
  · obtain ⟨j,_,u⟩ := h
    have eq : mark R k = env R d e j := Subtype.ext u
    by_cases l : j<5
    · rw [R5TranslateEnd.env,if_pos l] at eq
      exact (small_ne R l k eq.symm).elim
    obtain ⟨i,rfl⟩ : ∃i, j=i+5 := ⟨j-5,by omega⟩
    rw [program_tag] at eq
    have v : k=prog R d e i := by simpa only [mark,R.succ_injective.eq_iff] using eq
    have t : AtomAt J (ruleFor J R A d e) (env R d e (i+5)) (labels F (tests (Fuel C) d e) (i+5)) :=
      catalogue_read co g _
    rw [program_tag,← eq] at t
    have q : labels F (tests (Fuel C) d e) (i+5) = runAt C k := by
      funext x y
      simp only [labels,by_number R sp.reserved,runAt,v]
    rw [q] at t
    exact t a
  exact other h ((elsewhere h).mp a)

end
end R5TranslateFixed
