import R4PrefixArchive

/-! 普通种子的单链。正下标先将多余的末指针逐层推向外部空列。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
namespace R5Pos
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry

def head (v : ℕ) (h : Expr) := Column.nil.snoc v h
def single (c : Column) := Expr.nil.snoc c
noncomputable def chain (v : ℕ) : ℕ → Expr → Expr
  | 0, x => x
  | n+1, x => single (head v (chain (v+1) n x))
noncomputable def file (n : ℕ) (x : Expr) := one.append (chain 1 n x)
def extra (c : Column) (r : ℕ) := single (c.snoc r .nil)

variable {b x h : Expr} {k i r n d l : ℕ} {c : Column}

theorem prepend_file (b : Expr) (i n : ℕ) (x : Expr) : b.append (chain i (n+1) x) =
    b.snoc (head i (chain (i+1) n x)) := by rw [chain,single,Expr.append_snoc,Expr.append_nil]

theorem nil_app (y : Expr) : Expr.nil.append y = y := Scope.cols_inj (by rw [Expr.columns_append];rfl)

theorem chain_prefix (i n : ℕ) (b : Expr) (u : AtomPrefix x h) :
    AtomPrefix (b.append (chain i n x)) (b.append (chain i n h)) := by
  induction n generalizing i b with
  | zero =>
    rw [chain,chain]
    induction u with
    | columns t => exact .columns (by rw [Expr.columns_append,Expr.columns_append];obtain ⟨z,u⟩ := t;exact ⟨z,by rw [List.append_assoc,u]⟩)
    | heads a e => rw [Expr.append_snoc,Expr.append_snoc];exact .heads a e
    | inside e => rw [Expr.append_snoc,Expr.append_snoc];exact .inside e
    | trans _ _ u v => exact .trans u v
  | succ n ih =>
    rw [prepend_file,prepend_file]
    have p := ih (i+1) .nil
    rw [nil_app,nil_app] at p
    exact .inside p

theorem clip (g : Generated (file n x)) (u : AtomPrefix h x) : Generated (file n h) :=
  generated g (Archive.atom g (chain_prefix _ _ _ u))

theorem hit (g : Generated x) (s : Raw.fs x i = some h) : Generated h := by
  by_cases e : x = .nil
  · subst x; cases s;exact g
  exact generated g (.single ⟨e,i,s⟩)

theorem read_chain (i n r : ℕ) (nc : c ≠ .nil) :
    locate i (chain i n (extra c r)) = some ⟨r,i+n+1,c,n,false⟩ := by
  induction n generalizing i with
  | zero => simp [chain,extra,single,locate,nc,Expr.columns]
  | succ n ih =>
    rw [chain,single,head,locate,show i+Expr.nil.columns.length+1=i+1 from rfl,ih]
    simp [above,show i+1+n=i+(n+1) by omega]

theorem replace_tail (i n : ℕ) (c : Column) (cs : List Column) :
    replace 0 0 cs n (chain i n (single c)) = chain i n (Expr.ofColumns cs) := by
  induction n generalizing i with
  | zero => rw [chain,chain,single,replace,fixed0];rfl
  | succ n ih => rw [chain,chain,single,head,replace,ih,fixed0,fixedCol];rfl

theorem replace_file (n : ℕ) (c : Column) (cs : List Column) :
    replace 0 0 cs n (file n (single c)) = file n (Expr.ofColumns cs) := by
  cases n with
  | zero =>
    rw [file,chain,single,Expr.append_snoc,Expr.append_nil,replace,fixed0,file,chain]
    exact Scope.cols_inj (by rw [TBMSY.Band.list_columns,Expr.columns_append,TBMSY.Band.list_columns])
  | succ n =>
    rw [file,prepend_file,head,replace,replace_tail,fixed0,fixedCol,file,prepend_file];rfl

theorem owner (b : Expr) (k i l : ℕ) (e : k+b.columns.length = i) (nc : c ≠ .nil)
    (y : Expr) (u : run k (b.append (chain i (l+1) (extra c (i+1)))) 1 = some y) :
    ∃ h, y = b.append (chain i (l+1) (single (c.snoc i h))) := by
  let t := chain (i+1) l (extra c (i+1))
  let f : Focus := ⟨i+1,i+1+l+1,c,l+1,false⟩
  let s := b.snoc (head i t)
  have len : k+s.columns.length = i+1 := by simp [s,Expr.columns];omega
  have idx : s.columns[f.root-k-1]?.getD .nil = head i t := by
    have a : f.root-k-1 = b.columns.length := by dsimp [f];omega
    rw [a];simp [s,Expr.columns]
  have aft : Expr.ofColumns (s.columns.drop (f.root-k)) = .nil := by
    rw [List.drop_eq_nil_of_le (by dsimp [f];omega)];rfl
  rw [prepend_file,head,run,e,read_chain _ _ _ nc] at u
  simp only [Bool.false_eq_true,false_and,if_false,false_or,lt_self_iff_false] at u
  change splice k s f 1 = some y at u
  rw [splice,if_neg (by dsimp [f];omega),idx,aft] at u
  let a := retain f.root (f.tail-f.root) (head i t).entries c.entries
  have full : a = [(i,t)] := by
    have sub : a <:+ [(i,t)] := Scope.retained _ _ (head i t).entries _
    by_cases eq : a = []
    · change (if 0 < 1 ∧ Expr.nil = .nil ∧ a = [] then none else some _) = some _ at u
      rw [if_pos ⟨by decide,rfl,eq⟩] at u;contradiction
    exact sub.eq_of_length_le (List.length_pos_iff.mpr eq)
  dsimp only at u
  rw [show retain f.root (f.tail-f.root) (head i t).entries c.entries = _ from full,if_neg (by simp),
    loop,prepend,if_pos rfl] at u
  simp only [f,Nat.zero_mul,Scope.low_zero,loop,insertHigh,show Column.ofEntries [(i,t)] = head i t by rfl,
    head,Column.entries,List.nil_append,List.map_nil] at u
  let h := replace (i+1) ((0+1)*(i+1+l+1-(i+1))) [] (l+1-1) t
  have a : Column.ofEntries (c.entries ++ [(i,h)]) = c.snoc i h := column_eq (entries_of_list _)
  refine ⟨h,(Option.some.inj u).symm.trans ?_⟩
  rw [a,prepend_file,head]
  simp only [s,t,head,extra,replace,fixed0,fixedCol,replace_tail]
  simp only [bump,Nat.not_lt_zero,if_false,Nat.add_zero];rfl

theorem climb (d : ℕ) (i k l : ℕ) (b y : Expr) (e : k+b.columns.length=i) (nc : c ≠ .nil)
    (u : run k (b.append (chain i (d+l+1) (extra c (i+d+1)))) 1 = some y) :
    ∃ h, y = b.append (chain i (d+l+1) (single (c.snoc (i+d) h))) := by
  induction d generalizing i k b y with
  | zero => simp only [Nat.zero_add,Nat.add_zero] at u ⊢;exact owner _ _ _ _ e nc _ u
  | succ d ih =>
    rw [show d+1+l+1=d+l+1+1 by omega,show i+(d+1)=i+1+d by omega,prepend_file,head,run,e,
      read_chain _ _ _ nc] at u
    simp only [Bool.false_eq_true,false_and,if_false,false_or,show i+1 < i+1+d+1 by omega,if_true] at u
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp u
    obtain ⟨h,hz⟩ := ih (i+1) (i+1) .nil z rfl (by rw [nil_app];exact hz)
    rw [nil_app] at hz
    refine ⟨h,?_⟩
    rw [hz,show d+1+l+1=d+l+1+1 by omega,show i+(d+1)=i+1+d by omega,prepend_file];rfl

theorem lower_parent (nc : c ≠ .nil) (lt : r ≤ n) (g : Generated (file n (extra c (r+1)))) :
    Generated (file n (extra c 1)) := by
  induction r with
  | zero => exact g
  | succ d ih =>
    obtain ⟨y,u⟩ := R4Validity.all_indices _ g 1
    have m : n=d+(n-(d+1))+1 := by omega
    have q := climb d 1 0 (n-(d+1)) one y rfl nc (by rw [←m,show 1+d=d+1 by omega];exact u)
    rw [←m,show 1+d=d+1 by omega] at q
    obtain ⟨h,rfl⟩ := q
    exact ih (by omega) (clip (hit g u) (.inside (.columns List.nil_prefix)))

end R5Pos
