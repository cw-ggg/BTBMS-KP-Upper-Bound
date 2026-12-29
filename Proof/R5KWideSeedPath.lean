import R5KFairOrdinarySource

/-! 最小下标地址以真实展开为边，比较时真延长在前。 -/
set_option autoImplicit false
namespace R5KWideSeed
open BTBMS BTBMS.Scan BTBMS.Closure QB.History.Phys OneY.PairPTO.KB
open R5TRExtraComplete (globalWO)
variable {E F G : Forest} {p q : List ℕ}

theorem cover (s : IsStd E) (t : IsStd F) (l : F < E) :
    ∃ n ≤ mu F + 1, ∃ U, expand E n = some U ∧ F ≤ U := by
  by_cases d : E.cols.getLast? = some []
  · obtain ⟨i,U,h,k,_⟩ := cofinal t (std_inL s) l
    have a := (stepKind_deletion_iff _).mpr d
    exact ⟨0,Nat.zero_le _,U,(expand_deletion a 0).trans ((expand_deletion a i).symm.trans h),k⟩
  obtain ⟨i,U,_,b,e,k⟩ := cofinal_bound t (std_inL s) l d
  exact ⟨i,b,U,e,k.le⟩

inductive Path : Forest → Forest → List ℕ → Prop where
  | stop (E : Forest) : Path E E []
  | move {E U F : Forest} {n : ℕ} {p : List ℕ} : expand E n = some U → U < E →
      (∀ i < n, ∀ V, expand E i = some V → V < F) → Path U F p → Path E F (n :: p)

theorem Path.read (a : Path E F p) : follow E p = some F ∧ F ≤ E := by
  induction a with
  | stop => exact ⟨rfl,le_rfl⟩
  | move e l _ _ ih => exact ⟨by rw [follow,e,Option.bind_some,ih.1],ih.2.trans l.le⟩

theorem Path.before (a : Path E F p) (b : Path E G q) (c : Before p q) : F < G := by
  induction a generalizing G q with
  | stop => exact False.elim c
  | @move E U F n p e l _ t ih =>
    cases b with
    | stop => exact t.read.2.trans_lt l
    | move f _ k v =>
      rcases c with h|⟨rfl,h⟩
      · exact t.read.2.trans_lt (k n h _ e)
      cases Option.some.inj (e.symm.trans f)
      exact ih v h

theorem Path.compare (a : Path E F p) (b : Path E G q) : Before p q ↔ F < G := by
  refine ⟨a.before b,fun h => ?_⟩
  rcases Before.trichotomy p q with h'|rfl|h'
  · exact h'
  · exact (h.ne (Option.some.inj (a.read.1.symm.trans b.read.1))).elim
  exact (h.asymm (b.before a h')).elim

theorem Path.unique (a : Path E F p) (b : Path E F q) : p = q := by
  rcases Before.trichotomy p q with h|h|h
  · exact (lt_irrefl _ (a.before b h)).elim
  · exact h
  exact (lt_irrefl _ (b.before a h)).elim

theorem Path.digits (a : Path E F p) (s : IsStd E) : ∀ i ∈ p, i ≤ mu F + 1 := by
  induction a with
  | stop => simp
  | @move E U F n p e l k t ih =>
    have v := IsStd.expand n s e
    have u := t.read
    obtain ⟨i,b,V,w,r⟩ := cover s ((show Reach U F from ⟨p,u.1⟩).std v) (u.2.trans_lt l)
    exact List.forall_mem_cons.mpr ⟨le_trans (not_lt.mp fun h => r.not_gt (k i h V w)) b,ih v⟩

theorem Path.prefix (a : Path E F (p ++ q)) : ∃ U, Path E U p ∧ Path U F q := by
  induction p generalizing E with
  | nil => exact ⟨_,.stop _,a⟩
  | cons n p ih =>
    cases a with
    | move e l k t =>
      obtain ⟨U,r,s⟩ := ih t
      exact ⟨U,.move e l (fun i h V v => (k i h V v).trans_le s.read.2) r,s⟩

theorem locate (x y : BTBMS.Std) (l : y.val ≤ x.val) : ∃ p, Path x.val y.val p := by
  classical
  induction x using globalWO.wf.induction with
  | h x ih =>
    rcases l.eq_or_lt with e|t
    · rw [e]; exact ⟨[],.stop _⟩
    let ok (n : ℕ) := ∃ U, expand x.val n = some U ∧ y.val ≤ U
    have ex : ∃ n, ok n := by
      obtain ⟨n,_,a⟩ := cover x.property y.property t
      exact ⟨n,a⟩
    obtain ⟨U,e,f⟩ := Nat.find_spec ex
    have ne : x.val ≠ Tree.empty := fun w => (t.trans_eq w).not_ge (empty_le_forest _)
    have v := std_inL x.property
    have g := expand_lt ne v.1 v.2.1 e
    obtain ⟨p,r⟩ := ih ⟨U,.expand _ x.property e⟩ g f
    exact ⟨_,.move e g (fun i h V w => lt_of_not_ge fun k => Nat.find_min ex h ⟨V,w,k⟩) r⟩

abbrev Below (x : BTBMS.Std) := {y : BTBMS.Std // BTBMS.Std.lt y x}
abbrev prior (x : BTBMS.Std) := Subrel BTBMS.Std.lt (fun y => BTBMS.Std.lt y x)
abbrev Words (x : BTBMS.Std) := {p : List ℕ // p ≠ [] ∧ ∃ F, Path x.val F p}
abbrev earlier (x : BTBMS.Std) (p q : Words x) := Before p.val q.val
noncomputable def address {x : BTBMS.Std} (y : Below x) : List ℕ :=
  (locate x y.val (show y.val.val < x.val from y.property).le).choose

theorem address_spec {x : BTBMS.Std} (y : Below x) : Path x.val y.val.val (address y) :=
  (locate x y.val (show y.val.val < x.val from y.property).le).choose_spec

theorem strict_path (a : Path E F p) (ne : p ≠ []) : F < E := by
  cases a with
  | stop => contradiction
  | move _ l _ r => exact r.read.2.trans_lt l

theorem address_ne {x : BTBMS.Std} (y : Below x) : address y ≠ [] := by
  intro h
  have e := (address_spec y).read.1
  rw [h] at e
  exact (show y.val.val < x.val from y.property).ne (Option.some.inj e).symm

noncomputable def dictionary (x : BTBMS.Std) : prior x ≃r earlier x where
  toEquiv := Equiv.ofBijective (fun y => ⟨address y,address_ne y,_,address_spec y⟩) (by
    constructor
    · intro y z h
      have e : address y = address z := congrArg Subtype.val h
      have u := (address_spec y).read.1
      rw [e] at u
      exact Subtype.ext (Subtype.ext (Option.some.inj (u.symm.trans (address_spec z).read.1)))
    rintro ⟨p,b,F,a⟩
    let y : Below x := ⟨⟨F,(show Reach x.val F from ⟨p,a.read.1⟩).std x.property⟩,strict_path a b⟩
    exact ⟨y,Subtype.ext ((address_spec y).unique a)⟩)
  map_rel_iff' := fun {a b} => (address_spec a).compare (address_spec b)

#print axioms dictionary
#print axioms Path.prefix
#print axioms Path.digits
end R5KWideSeed
