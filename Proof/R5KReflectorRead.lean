import R5KReflectorTemplate

/-! 用任意内部键长的一带正图重放表构造矩阵所需的两份码。 -/
set_option autoImplicit false
namespace R5KReflector
open OneY.PairPTO.ACA Geo OmegaY.PTO.Sentence R5KZero
noncomputable section
variable {N X : Type} [LinearOrder N] [Zero N] [LinearOrder X]
  {W : ℕ → N → N → Prop} (R : RawModel W) (e : N ≃ X) {k : N}
  (T : Key k X → X → X → Prop)

/-- 原表不必按起点裁剪。只在有码输入上使用它。 -/
structure Positive (M : Model N) (e : N ≃ X) {k : N}
    (T : Key k X → X → X → Prop) : Prop where
  seed : ∃ a b, T (fun _ => ⊤) a b
  strict : ∀ p a b, T (key M e k p) a b → a < b
  down : ∀ p q a b, Earlier (key M e k p) (key M e k q) → T (key M e k q) a b →
    T (key M e k p) a b
  replay : ∀ θ a b, T (key M e k θ) a b → ∀ n f,
    StrictMono (place M e n f) → (∀ i, place M e n f i < b) →
    ∃ g, StrictMono (place M e n g) ∧ (∀ i, place M e n f i < a →
      place M e n g i = place M e n f i) ∧ (∀ i, place M e n g i < a) ∧
      ∀ t : Template k n, Coded M t →
        (∀ i j, T (eval t (place M e n f)) (place M e n f i) (place M e n f j) →
          T (eval t (place M e n g)) (place M e n g i) (place M e n g j)) ∧
        (∀ i, Earlier (eval t (place M e n f)) (key M e k θ) →
          T (eval t (place M e n f)) (place M e n f i) b →
          T (eval t (place M e n g)) (place M e n g i) a)

def labels (z : N) := e (R.left z) < e (R.right z)
def table (z : N) := R.left (R.left z) = 0 ∧
  Fits (key R.M e k (R.right (R.left z))) (e (R.left (R.right z))) ∧
  T (key R.M e k (R.right (R.left z))) (e (R.left (R.right z))) (e (R.right (R.right z)))

abbrev A := dataAt R.toRaw k (labels R e) (table R e T)

theorem order_eq : decode W (labels R e) = (fun x y => e x < e y) := by
  funext x y
  exact propext ((decode_eq R.toRaw _ x y).trans (by simp [labels,R.left_pair,R.right_pair]))

theorem edge (l p x y : N) : (A R e T).R l p x y ↔
    l = 0 ∧ Fits (key R.M e k p) (e x) ∧ T (key R.M e k p) (e x) (e y) := by
  change decode W (table R e T) (R.pair l p) (R.pair x y) ↔ _
  rw [decode_eq R.toRaw]
  simp [table,R.left_pair,R.right_pair]

theorem num_eq : languageAt W k (labels R e) (table R e T) 2 = (· < ·) := R.less
theorem lab_eq : languageAt W k (labels R e) (table R e T) 0 =
    (fun x y => e x < e y) := order_eq R e
theorem val_eq : (A R e T).val = R.M.atIndex := funext fun _ => funext fun _ => R.get _ _
theorem succ_eq : (A R e T).S = R.M.S := R.s
theorem zero_eq : (A R e T).z = 0 := R.z
theorem arity_eq : (A R e T).arity = k := rfl
theorem layer_eq : (A R e T).layers = R.M.S 0 := by
  change R.S R.zero = _
  rw [R.s,R.z]

theorem lt_eq (x y : N) : (A R e T).Lt x y ↔ digit R.M e x < digit R.M e y := by
  simp only [Data.Lt,succ_eq,zero_eq,lab_eq]
  rcases Local.split_num R.M x with rfl|⟨a,rfl⟩ <;>
    rcases Local.split_num R.M y with rfl|⟨b,rfl⟩ <;>
    simp [Local.nz,Ne.symm (Local.nz R.M _), (Local.inj R.M).eq_iff]

theorem le_eq (x y : N) : (A R e T).Le x y ↔
    digit R.M e x = ⊤ ∨ digit R.M e x ≤ ↑(e y) := by
  simp only [Data.Le,succ_eq,zero_eq,lab_eq]
  rcases Local.split_num R.M x with rfl|⟨a,rfl⟩ <;>
    simp [Local.nz,Ne.symm (Local.nz R.M _),(Local.inj R.M).eq_iff,le_iff_eq_or_lt]

theorem fits_eq (p x : N) : (A R e T).Fits p x ↔ Fits (key R.M e k p) (e x) := by
  simp only [Data.Fits,num_eq,arity_eq,val_eq,le_eq,lt_eq,not_lt]
  constructor
  · intro h
    refine ⟨?_,fun i => (h i.val i.property).1⟩
    intro i j l
    rcases l.eq_or_lt with rfl|a
    · exact le_rfl
    exact (h j.val j.property).2 i.val a
  · intro h i l
    exact ⟨h.2 ⟨i,l⟩,fun j a => h.1 (show (⟨j,a.trans l⟩ : I k) ≤ ⟨i,l⟩ from a.le)⟩

theorem earlier_eq (p q : N) : (A R e T).Earlier p q ↔ Earlier (key R.M e k p) (key R.M e k q) := by
  simp only [Data.Earlier,num_eq,arity_eq,val_eq,lt_eq]
  constructor
  · rintro ⟨i,l,d,a⟩
    exact ⟨⟨i,l⟩,d,fun j b => congrArg (digit R.M e) (a j.val b)⟩
  · rintro ⟨i,d,a⟩
    exact ⟨i.val,i.property,d,fun j b => digit_injective R.M e (a ⟨j,b.trans i.property⟩ b)⟩

theorem equal_eq (p q : N) : (A R e T).Equal p q ↔ key R.M e k p = key R.M e k q := by
  simp only [Data.Equal,num_eq,arity_eq,val_eq]
  exact ⟨fun h => funext fun i => congrArg (digit R.M e) (h i.val i.property),
    fun h i l => digit_injective R.M e (congrFun h ⟨i,l⟩)⟩

theorem inc_eq (n f : N) : (A R e T).Inc n f ↔ StrictMono (place R.M e n f) := by
  simp only [PairClause.Reading.Inc,num_eq,lab_eq,val_eq]
  exact ⟨fun h i j a => h _ _ a j.property,
    fun h i j a b => h (show (⟨i,a.trans b⟩ : I n) < ⟨j,b⟩ from a)⟩

theorem low_eq (n f b : N) : (A R e T).Low n f b ↔ ∀ i, place R.M e n f i < e b := by
  simp only [PairClause.Reading.Low,num_eq,lab_eq,val_eq]
  exact ⟨fun h i => h _ i.property, fun h i l => h ⟨i,l⟩⟩

theorem move_eq (n f g p q : N) : (A R e T).Move n f g p q ↔
    ∃ t : Template k n, Coded R.M t ∧ key R.M e k p = eval t (place R.M e n f) ∧
      key R.M e k q = eval t (place R.M e n g) := by
  simp only [Data.Move,Data.Carry,num_eq,arity_eq,val_eq,succ_eq,zero_eq]
  exact ⟨template_of_move R.M e k n f g p q,fun ⟨_,_,a,b⟩ => move_of_template R.M e a b⟩

omit [LinearOrder X] in
theorem top_code (M : Model N) (e : N ≃ X) (k : N) :
    ∃ t, (∀ i, i < k → M.atIndex t i = 0) ∧ key M e k t = fun _ => ⊤ := by
  obtain ⟨t,h⟩ := M.collect (M.K 0) k
  exact ⟨t,h,funext fun i => by rw [key,h _ i.property,digit_zero]⟩

def untrimmed (z : N) :=
  T (key R.M e k (R.right (R.left z))) (e (R.left (R.right z))) (e (R.right (R.right z)))

/-- 同一次重放同时满足所有内部边和端点边。带号严格下降的分支不可能。 -/
theorem reflect (P : Positive R.M e T) : (A R e T).Reflect := by
  intro n c l θ b f z hc hz inc low a
  rw [num_eq] at hc
  rw [val_eq] at hz
  rw [inc_eq] at inc
  rw [low_eq] at low
  obtain ⟨rfl,_,t⟩ := (edge R e T _ _ _ _).mp a
  obtain ⟨g,ig,fix,lg,pres⟩ := P.replay _ _ _ t n f inc low
  refine ⟨g,(inc_eq R e T n g).mpr ig,?_,(low_eq R e T _ _ _).mpr lg,?_,?_⟩
  · simp only [num_eq,val_eq]
    intro i h
    apply e.injective
    apply fix ⟨i,h.trans hc⟩
    exact (inc (show (⟨i,h.trans hc⟩ : I n) < ⟨c,hc⟩ from h)).trans_eq (congrArg e hz)
  · simp only [Data.Inside,num_eq,move_eq,edge,val_eq]
    rintro j p q x y hx hy ⟨u,hu,v,w⟩ ⟨zj,fp,tp⟩
    rw [v] at fp tp
    rw [w]
    have fit := (fits_eval ig u ⟨x,hx⟩).mpr ((fits_eval inc u ⟨x,hx⟩).mp fp)
    exact ⟨zj,fit,(pres u hu).1 ⟨x,hx⟩ ⟨y,hy⟩ tp⟩
  · simp only [Data.Endpoint,num_eq,move_eq,edge,val_eq,earlier_eq]
    rintro j p q x hx ⟨u,hu,v,w⟩ early ⟨rfl,fp,tp⟩
    have d := (early.resolve_left (lt_irrefl _)).2
    rw [v] at fp tp d
    rw [w]
    have fit := (fits_eval ig u ⟨x,hx⟩).mpr ((fits_eval inc u ⟨x,hx⟩).mp fp)
    exact ⟨rfl,fit,(pres u hu).2 ⟨x,hx⟩ d tp⟩

theorem laws (P : Positive R.M e T) : (A R e T).Laws := by
  refine ⟨?_,?_,?_,?_,?_,?_,reflect R e T P⟩
  · rw [lab_eq]
    exact fun _ => lt_irrefl _
  · rw [lab_eq]
    exact fun _ _ _ => lt_trans
  · rw [lab_eq]
    intro x y
    exact (lt_trichotomy (e x) (e y)).imp_right (Or.imp_left (fun h => e.injective h))
  · obtain ⟨x,y,t⟩ := P.seed
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨b,rfl⟩ := e.surjective y
    obtain ⟨p,hp,h⟩ := top_code R.M e k
    rw [← h] at t
    simp only [lab_eq,Data.High,num_eq,arity_eq,val_eq,zero_eq,layer_eq,edge]
    refine ⟨a,b,P.strict _ _ _ t,p,fun i l => (hp i l).symm,fun j hj =>
      ⟨le_antisymm (R.M.lt_next_iff.mp hj) (R.M.zero j),?_,t⟩⟩
    rw [h]
    exact ⟨monotone_const,fun _ => Or.inl rfl⟩
  · simp only [edge,num_eq,layer_eq,fits_eq,lab_eq]
    rintro _ _ _ _ ⟨rfl,fit,t⟩
    exact ⟨R.M.lt_next 0,fit,P.strict _ _ _ t⟩
  · simp only [fits_eq,earlier_eq,equal_eq,edge]
    rintro l p q x y fp h ⟨z,_,t⟩
    exact ⟨z,fp,h.elim (fun d => P.down _ _ _ _ d t) (fun d => d.symm ▸ t)⟩

theorem single {D : (N → Prop) → Prop} (p : Positive R.M e T) (l : D (labels R e))
    (u : D (table R e T)) (w : Induct D (fun x y => e x < e y)) : Single W D k := by
  exact ⟨_,l,_,u,((A R e T).real_body _).mpr (laws R e T p),by rwa [order_eq]⟩

#print axioms single
end
end R5KReflector
