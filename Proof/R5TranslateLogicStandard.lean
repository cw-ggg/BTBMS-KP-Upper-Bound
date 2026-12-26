import R5TranslateLogicMap

/-! 标准数上按原 Ren 拆解。只有确实自由的变量须在两层环境间传递。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5TranslateLogic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperChecker R5UpperKB.Machine
open R5UpperTranslation Encodable Denumerable Function Formula
noncomputable section
local notation "M" => RawModel.standardModel

theorem pair_std (x y : ℕ) : (M).pair x y = Nat.pair x y := rfl
theorem succ_std (x : ℕ) : (M).S x = x+1 := rfl

theorem unpack_std (e : Ctx) : unpack (encode e) = e := by
  rcases e with ⟨f,g,q⟩
  simp only [unpack,encode_prod_val,tag,val,Nat.unpair_pair,ofNat_encode,
    show encode q = formulaCode q from rfl,read_code]

theorem target_std (f g : MapN) (q : Formula) : target M (encode (f,g,q)) = formulaCode q := by
  simp only [target,proj₂,encode_prod_val,val,Nat.unpair_pair]; rfl

theorem lookup_std (s : Bool) (f g : MapN) (q : Formula) (i : ℕ) :
    lookup M s (encode (f,g,q)) i = sub (if s then g else f) i := by
  rw [lookup,pair_std,Prog.std]; simp only [tag,val,Nat.unpair_pair,unpack_std]

theorem cap_std (e : Ctx) (p : Formula) : cap M (encode e) (formulaCode p) = high p e := by
  rw [cap,pair_std,Prog.std]; simp only [tag,val,Nat.unpair_pair,unpack_std,read_code]

theorem live_std (l : ℕ) (f g : MapN) (p q : Formula) :
    Live M l (encode (f,g,q)) (formulaCode p) ↔
    high p (f,g,q) < l ∧ Ren (sub f) (sub g) p q := by
  rw [Live,cap_std,target_std,pair_std,run_std]
  simp only [tag,val,Nat.unpair_pair,unpack_std,read_code,isCode_std,true_and]
  exact and_iff_right_of_imp fun h => (le_high _ _).trans_lt h.1

theorem free_code {s i p} (h : Formula.free s i p) : i ≤ formulaCode p := by
  induction p with
  | eq x y | mem x y =>
    apply le_trans _ (Nat.right_le_pair _ _)
    have hi : i=x ∨ i=y := by cases s <;> simp [free] at h <;> tauto
    rcases hi with rfl|rfl
    · exact Nat.left_le_pair _ _
    exact Nat.right_le_pair _ _
  | rel a x y =>
    apply le_trans _ (Nat.right_le_pair _ _)
    apply le_trans _ (Nat.right_le_pair _ _)
    rcases h.2 with rfl|rfl
    · exact Nat.left_le_pair _ _
    exact Nat.right_le_pair _ _
  | neg p ih => exact (ih h).trans (Nat.right_le_pair _ _)
  | and p q a b =>
    apply le_trans _ (Nat.right_le_pair _ _)
    rcases h with m|m
    · exact (a m).trans (Nat.left_le_pair _ _)
    exact (b m).trans (Nat.right_le_pair _ _)
  | ex x p ih | exSet x p ih =>
    exact ((ih h.2).trans (Nat.right_le_pair _ _)).trans (Nat.right_le_pair _ _)

theorem use_std (s : Bool) (f g : MapN) (q p : Formula) (i j : ℕ) :
    Use M s (encode (f,g,q)) (formulaCode p) i j ↔
      p.free s i ∧ sub (if s then g else f) i=j := by
  rw [Use,free_std,lookup_std,succ_std]
  exact and_iff_right_of_imp (fun h => Nat.lt_succ_of_le (free_code h.1))

theorem down_std {l : ℕ} {f g : MapN} {p q a b : Formula}
    (u : high a (f,g,b) < l) (r : Ren (sub f) (sub g) a b)
    (h : ∀ s i, a.free s i → p.free s i) :
    Down M l (encode (f,g,q)) (formulaCode p) (formulaCode a) (formulaCode b) := by
  have c (s) : Carry M s (encode (f,g,q)) (formulaCode p) (encode (f,g,b)) (formulaCode a) := by
    intro i _ m; rw [use_std,lookup_std]; exact ⟨h s i ((free_std _ _ _).mp m),rfl⟩
  exact ⟨_,(le_high _ _).trans_lt u,(live_std _ _ _ _ _).mpr ⟨u,r⟩,target_std _ _ _,c false,c true⟩

def quantified (s : Bool) (x : ℕ) (p : Formula) := if s then p.exSet x else p.ex x

theorem bind_std {s : Bool} {l x y : ℕ} {f g : MapN} {p q : Formula}
    (h : high (quantified s x p) (f,g,quantified s y q) < l)
    (r : Ren (sub f) (sub g) (quantified s x p) (quantified s y q)) :
    Bind M s l (encode (f,g,quantified s y q)) (formulaCode (quantified s x p)) := by
  cases s <;> unfold quantified at h r ⊢ <;> simp only [Bool.false_eq_true,↓reduceIte] at h r ⊢
  all_goals
    first | rw [re] at r | rw [rs] at r
    rw [high] at h
    have a := (max_lt_iff.mp h).2
    simp only [pushCtx,fst,right,arg,snd,formulaCode,tag,val,Nat.unpair_pair,read_code,
      Bool.false_eq_true,↓reduceIte] at a
    unfold Bind
    simp only [target_std,proj₁,proj₂,formulaCode,tag,val,Nat.unpair_pair]
    first | rw [← formulaCode.eq_6] | rw [← formulaCode.eq_7]
    refine ⟨_,(le_high _ _).trans_lt a,(live_std _ _ _ _ _).mpr ⟨a,?_⟩,target_std _ _ _,?_,?_⟩
    · rw [sub_cons]; exact r.2
    · intro i _ m
      rw [use_std,lookup_std]; have z := (free_std _ _ _).mp m; simp [free] at z ⊢; exact z
    intro i _ m
    have b := (free_std _ _ _).mp m
    by_cases e : i=x
    · exact .inl ⟨e,by rw [lookup_std]; simp [sub_cons,e]⟩
    exact .inr ⟨e,by rw [lookup_std]; simpa [sub_cons,e] using r.1 i b e,
      by rw [use_std,lookup_std]; simp [free,b,sub_cons,e]⟩

theorem step_std (l : ℕ) (f g : MapN) (p q : Formula) (u : high p (f,g,q) < l)
    (r : Ren (sub f) (sub g) p q) : Step M l (encode (f,g,q)) (formulaCode p) := by
  cases r with
  | eq | rel | mem =>
    all_goals
      unfold Step
      simp only [target_std,proj₁,proj₂,formulaCode,tag,val,Nat.unpair_pair,num_std]
      first | rw [← formulaCode.eq_1] | rw [← formulaCode.eq_2] | rw [← formulaCode.eq_3]
      simp only [use_std,free,Bool.false_eq_true,↓reduceIte]
      simp
  | neg a =>
    simp only [high,inside,arg,val,formulaCode,Nat.unpair_pair,read_code,max_lt_iff] at u
    refine ⟨?_,.inr (.inr (.inr (.inl ⟨?_,?_⟩)))⟩
    · simp only [target_std,proj₁,formulaCode,tag,Nat.unpair_pair]
    · simp only [proj₁,formulaCode,tag,Nat.unpair_pair,num_std]
    simp only [target_std,proj₂,formulaCode,val,Nat.unpair_pair]
    rw [← formulaCode.eq_4]; exact down_std u.2 a (fun _ _ v => v)
  | and a b =>
    simp only [high,left,right,fst,snd,arg,tag,val,formulaCode,Nat.unpair_pair,read_code,max_lt_iff] at u
    refine ⟨?_,.inr (.inr (.inr (.inr (.inl ⟨?_,?_,?_⟩))))⟩
    · simp only [target_std,proj₁,formulaCode,tag,Nat.unpair_pair]
    · simp only [proj₁,formulaCode,tag,Nat.unpair_pair,num_std]
    all_goals
      simp only [target_std,proj₂,proj₁,formulaCode,val,tag,Nat.unpair_pair]
      rw [← formulaCode.eq_5]
    · exact down_std u.2.1 a (fun _ _ v => .inl v)
    exact down_std u.2.2 b (fun _ _ v => .inr v)
  | @ex _ _ p q x y a b =>
    refine ⟨?_,.inr (.inr (.inr (.inr (.inr (.inl ⟨?_,bind_std (s:=false) (x:=x) (y:=y) (p:=p)
      (q:=q) u (.ex a b)⟩)))))⟩
    · simp only [target_std,proj₁,formulaCode,tag,Nat.unpair_pair]
    simp only [proj₁,formulaCode,tag,Nat.unpair_pair,num_std]
  | @exSet _ _ p q x y a b =>
    refine ⟨?_,.inr (.inr (.inr (.inr (.inr (.inr ⟨?_,bind_std (s:=true) (x:=x) (y:=y) (p:=p)
      (q:=q) u (.exSet a b)⟩)))))⟩
    · simp only [target_std,proj₁,formulaCode,tag,Nat.unpair_pair]
    simp only [proj₁,formulaCode,tag,Nat.unpair_pair,num_std]

theorem forest_std (l n : ℕ) : Forest M l n := by
  intro p _ c e _ t
  have hp : formulaCode (read p) = p := (run_std canon p).mp c
  have hc : formulaCode (read (val (val e))) = val (val e) := (run_std canon _).mp t.2.2.1
  have he : encode (unpack e) = e := by
    simp only [unpack,encode_prod_val,encode_ofNat,show ∀ q : Formula, encode q = formulaCode q from fun _ => rfl,hc]
    simp only [val,tag,Nat.pair_unpair]
  rw [← hp,← he] at t ⊢
  generalize unpack e = d at t ⊢
  rcases d with ⟨f,g,q⟩
  exact (live_std _ _ _ _ _).mp t |>.elim (step_std _ _ _ _ _)

theorem init_std (s : Bool) (x y : ℕ) (q : Formula) :
    init M s x y (formulaCode q) = encode (pushCtx s [] [] x y q) := by
  cases s <;> rfl

theorem root_std (s : Bool) (x y : ℕ) (p q : Formula) :
    Root M s x y (init M s x y (formulaCode q)) (formulaCode p) := by
  intro i _
  rw [init_std]
  cases s <;> simp only [pushCtx,Bool.false_eq_true,↓reduceIte,lookup_std,sub_cons]
  all_goals
    by_cases t : i=x
    · subst i; exact ⟨.inl ⟨rfl,update_self _ _ _⟩,rfl⟩
    exact ⟨.inr ⟨t,update_of_ne t _ _⟩,rfl⟩

theorem rename_std (s : Bool) (x y : ℕ) (p q : Formula) :
    Rename M s x y (formulaCode p) (formulaCode q) ↔
    Ren (if s then id else update id x y) (if s then update id x y else id) p q := by
  unfold Rename
  simp only [forest_std,root_std,and_true]
  rw [init_std,cap_std,succ_std]
  cases s <;> simp only [pushCtx,Bool.false_eq_true,↓reduceIte,live_std,sub_cons,Nat.lt_succ_self,true_and]
  all_goals rfl

end
end R5TranslateLogic
