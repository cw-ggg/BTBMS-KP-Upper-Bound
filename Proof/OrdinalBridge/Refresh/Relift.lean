import OrdinalBridge.Refresh.Inside
import OrdinalBridge.Cap.CapFrame

/-! Move the initial marked block and every admissible continuation to an
arbitrary nonempty base. One inner static model covers the entire family.
The two-level allocation follows CapTop.outer, and the initial placement
specializes CapFrame.ready to the new base. -/
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.Relift
open IBLP IBLP.WF030 IBLP.Shift Ordinal TBMS.PTO Nested Next
open scoped Ordinal
noncomputable section
variable {X : Type} [LinearOrder X] {L : ℕ → ℕ → Prop}
  {W : Static L ((· < ·) : X → X → Prop)} {V A T : Diagram}
  {k q j n t : ℕ} {ρ : ℕ → ℕ} {m : Key} {a : Ordinal.{0}}

def fee (a : Ordinal.{0}) := ω+ω+(a+1)+1

inductive Continue (V : Diagram) : Key → ℕ → Diagram → Prop
  | start : Continue V ⟨V.length+1,[]⟩ (V.length+1) (locked V)
  | more {m o : Key} {t : ℕ} {T A : Diagram} : Continue V m t T →
      (Global m t T.length o A ∨ ∃ P a b d, Use m P a b d ∧ Local P a b d t T.length o A) →
      Continue V o (T.length+1) (T ++ A)

theorem outer [IsWellOrder ℕ L] (W : Static L ((· < ·) : X → X → Prop))
    (ha : fee a < type L) :
    ∃ k q ρ j n, Setup W k q ρ j n ∧ Fund box W k q ∧ a ≤ typein L j := by
  obtain ⟨n,hn⟩ := typein_surj L ha
  have hi : ω+ω+(a+1) < typein L n := (Order.lt_succ _).trans_eq hn.symm
  obtain ⟨j,hj⟩ := typein_surj L (hi.trans (typein_lt_type _ _))
  have jn := (typein_lt_typein L).mp (hj.trans_lt hi)
  have second (a : ℕ) : ω+(a : Ordinal.{0}) < typein L j :=
    (add_lt_add_right (natCast_lt_omega0 a) ω).trans_le (le_self_add.trans_eq hj.symm)
  choose r hr using fun a => typein_surj L ((second a).trans (typein_lt_type _ _))
  have up {a b : ℕ} (l : a < b) : L (r a) (r b) := by
    apply (typein_lt_typein L).mp
    rw [hr,hr];exact add_lt_add_right (Nat.cast_lt.mpr l) _
  let σ (i : ℕ) := r (1+i)
  have u : Scale L (r 1) σ := ⟨rfl,fun h => up (by omega)⟩
  have uj (a : ℕ) : L (σ a) j := (typein_lt_typein L).mp ((hr _).trans_lt (second _))
  have small (n : ℕ) : (n : Ordinal.{0}) < typein L (r 0) :=
    by rw [hr,Nat.cast_zero,add_zero];exact natCast_lt_omega0 n
  choose i eq using fun n => typein_surj L ((small n).trans (typein_lt_type _ _))
  let I : Beyond.Levels L := ⟨i,fun n => (typein_lt_typein L).mp (by rw [eq,eq];simp)⟩
  let ρ (N : ℕ) := i (3+N)
  have scale : Scale L (i 3) ρ := by
    refine ⟨rfl,?_⟩
    intro a b ab
    apply (typein_lt_typein L).mp
    unfold ρ
    rw [eq,eq];exact Nat.cast_lt.mpr (by omega)
  have below (N : ℕ) : L (ρ N) (r 0) := (typein_lt_typein L).mp ((eq _).trans_lt (small _))
  have p : Pays W (i 2) epsilon := pay_fn I 0
  have inner : Setup W (i 2) (i 3) ρ (r 0) (r 1) := ⟨p,I.lt 2,scale,below,up (by decide)⟩
  have low := _root_.trans inner.lo (_root_.trans (below 0) inner.hi)
  exact ⟨i 2,r 1,σ,j,n,⟨p,low,u,uj,jn⟩,box_fund inner,
    (Order.lt_succ _).le.trans (le_add_self.trans_eq hj.symm)⟩

theorem place (v : 0 < V.length) [IsWellOrder ℕ L] (l : L k q) (r : Scale L q ρ) (u : ∀ i, L (ρ i) j) (w : L j n)
    (ha : R V ≤ typein L j) (W : Static L ((· < ·) : X → X → Prop)) :
    Next.Frame W k q ρ j ⟨V.length+1,[]⟩ (V.length+1) (locked V) := by
  let C : Env X := ⟨∅,∅,by simp⟩
  obtain ⟨x,_,xp⟩ := send (W.initial n) w (C:=C) (by simp [Fits,C])
  obtain ⟨y,z,gy,gz,yz,zp⟩ := pair (W.initial n) w (C:=C.guard j x)
    (Fits.guard.mpr ⟨by simp [Fits,C],xp⟩)
  have kj := _root_.trans l (show L q j by rw [←r.base];exact u _)
  have xy := W.weaken (Fits.guard.mp gy).2 kj
  have xz := W.weaken (Fits.guard.mp gz).2 kj
  have s : Next.Frame W k q ρ j blank 0 V :=
    ⟨x,{y,z},x,.base v ((height yz ha).mono (Finset.subset_insert ..)) (by simp [xy,xz]),
      by simp [Below,W.valid zp,W.valid (W.trans yz zp)],xp⟩
  obtain ⟨x,T,y,s,b,e⟩ := s
  obtain ⟨z,v,gz,_,zv,vp⟩ := Higher.pair (W.initial n) w (C:=(C.guard j y).more T)
    (Fits.more.mpr ⟨Fits.guard.mpr ⟨by simp [Fits,C],e⟩,b⟩)
  have yz := (Fits.guard.mp (Fits.more.mp gz).1).2
  have b' := (Fits.more.mp gz).2
  exact ⟨_,_,_,s.push (.init (r.floor (W.weaken yz (u 0))) (r.floor (W.weaken zv (u 0)))) b',
    Finset.forall_mem_union.mpr ⟨b,by simp [W.valid (W.trans zv vp),W.valid vp]⟩,W.trans zv vp⟩

theorem Continue.frame [IsWellOrder ℕ L] (s : Continue V m t T) (v : 0 < V.length)
    (r : Setup W k q ρ j n) (h : R V ≤ typein L j) : Next.Frame W k q ρ j m t T := by
  induction s with
  | start => exact place v r.lo r.scale r.mid r.hi h W
  | more _ g ih => exact ih.more r.scale r.mid r.hi g

def Priced (a : Ordinal.{0}) (T : Diagram) :=
  ∃ V m t, 0 < List.length V ∧ R V ≤ a ∧ Continue V m t T ∧ Path D T

theorem static_all [IsWellOrder ℕ L] [WellFoundedLT X] (W : Static L ((· < ·) : X → X → Prop))
    (ha : fee a < type L) : ∀ {T}, Priced a T → R T ≤ typein ((· < ·) : X → X → Prop) W.E := by
  obtain ⟨k,q,ρ,j,n,s,f,h⟩ := outer W ha
  rintro T ⟨V,m,t,v,b,t',p⟩
  exact (t'.frame v s (b.trans h)).bound p f s.pay s.lo s.scale s.mid

open FairSeed (two_bounds)

theorem fee_small {β : Ordinal.{0}} (fixed : ω ^ β = β) (h : a < β) : ω ≤ fee a + 1 ∧ fee a + 1 < β := by
  have pos : 0 < β := (opow_pos _ omega0_pos).trans_eq fixed
  have one : 1 < β := (one_lt_opow.mpr ⟨one_lt_omega0,pos.ne'⟩).trans_eq fixed
  have omega : ω < β := (opow_one ω).symm.trans_lt
    (((isNormal_opow one_lt_omega0).strictMono one).trans_eq fixed)
  have d := isPrincipal_add_omega0_opow β
  rw [fixed] at d
  exact ⟨le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)),
    d (d (d (d omega omega) (d h one)) one) one⟩

/-- One strict bound for all permitted bases and all finite continuations at once. -/
theorem uniform {β : Ordinal.{0}} (fixed : ω ^ β = β)
    (inner : ∀ α, ω ≤ α → α < β → LocalStatic.Inside α β) (h : a < β) :
    ∃ b < β, ∀ {T}, Priced a T → R T ≤ b := by
  obtain ⟨l,u⟩ := fee_small fixed h
  obtain ⟨L,w,Y,o,f,e,b,⟨W⟩⟩ := inner _ l u
  exact ⟨_,(typein_lt_type _ W.E).trans b,static_all W ((Order.lt_succ _).trans_eq e.symm)⟩

/-- Admit an additional physical limit whose cofinal family is uniformly priced. -/
def Covered (a : Ordinal.{0}) (T : Diagram) :=
  Priced a T ∨ (Path D T ∧ 0 < (active T).pivot ∧ ∀ i, Priced a (op T (i+2)))

theorem cover_bound {β : Ordinal.{0}} (fixed : ω ^ β = β)
    (inner : ∀ α, ω ≤ α → α < β → LocalStatic.Inside α β) (h : a < β) :
    ∃ b < β, ∀ {T}, Covered a T → R T ≤ b := by
  obtain ⟨b,u,g⟩ := uniform fixed inner h
  refine ⟨b,u,?_⟩
  rintro T (p|⟨p,l,t⟩)
  · exact g p
  rw [expand_lim (sound030.ofPath p) l]
  exact Ordinal.iSup_le_iff.mpr fun i => g (t i)

theorem all_covered (h : a < FairSeed.two k) :
    ∃ b < FairSeed.two k, ∀ {T}, Covered a T → R T ≤ b :=
  cover_bound (two_bounds k).2.2.1 (fun _ => LocalStatic.two_inside) h

open Marked (ladder start tri)

theorem all_steps {c : ℕ} (e : T.length = c+1) (i : ℕ) :
    op (start T c) (i+2) = T ++ ladder c (i+2) := by
  have h : 0 < (active (start T c)).pivot := by rw [start,lastLine];exact Nat.zero_lt_succ _
  have len : (start T c).length-1=(T++tri c).length := by simp [start]
  rw [expand_op h,expand,Marked.raw e,len,ladder,←List.append_assoc,List.drop_left,
    show (start T c).dropLast=T++tri c from List.dropLast_concat]
  exact Next.dry_ladder (by rw [List.length_append,e];rfl) _ _

theorem Continue.rungs {c : ℕ} (s : Continue V (m.add c (c+1) (c+1)) (c+1) T)
    (e : T.length=c+1) (n : ℕ) : ∃ o t, Continue V o t (T ++ ladder c n) := by
  induction n generalizing T m c with
  | zero => simp only [ladder,List.append_nil];exact ⟨_,_,s⟩
  | succ n ih =>
    have s₁ := s.more (.inr ⟨m,c,c+1,c+1,Sub.refl _,.one _⟩)
    rw [e] at s₁
    have s₂ := s₁.more (.inr ⟨m,c,c+1,c+2,Sub.refl _,.two _ _⟩)
    rw [List.length_append,e,List.length_singleton] at s₂
    have s₃ := s₂.more (.inr ⟨m,c,c+1,c+2,Sub.refl _,.three _ _ (by omega)⟩)
    simp only [List.length_append,e,List.length_singleton,List.append_assoc] at s₃
    rw [ladder,←List.append_assoc]
    exact ih (c:=c+3) (m:=m.add c (c+1) (c+2)) s₃ (by rw [List.length_append,e];rfl)

theorem Continue.cover {c : ℕ} (s : Continue V (m.add c (c+1) (c+1)) (c+1) T)
    (v : 0 < V.length) (e : T.length = c+1) (p : Path D (Marked.start T c)) :
    Covered (R V) (Marked.start T c) := by
  refine .inr ⟨p,by rw [Marked.start,lastLine];exact Nat.zero_lt_succ _,fun i => ?_⟩
  have u := p.next (i+2) ((sound030.ofPath p).always _)
  rw [all_steps e] at u ⊢
  obtain ⟨o,t,h⟩ := s.rungs e (i+2)
  exact ⟨V,o,t,v,le_rfl,h,u⟩

#print axioms outer
#print axioms place
#print axioms static_all
#print axioms fee_small
#print axioms uniform
#print axioms cover_bound
#print axioms all_covered
#print axioms all_steps
#print axioms Continue.rungs
#print axioms Continue.cover
end
end OrdinalBridge.TbmsLower.Higher.Multi.Relift
