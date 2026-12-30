import R5PosSpine

/-! 任意普通种子连续两次放置，第二份具有自己的空首列。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
namespace R5Pos
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
variable {b x h : Expr} {i r n d l : ℕ} {c : Column}

def mark (i : ℕ) (x : Expr) := x.snoc (head i .nil)

theorem extcut (n i : ℕ) (c : Column) (g : Generated (file n ((single c).snoc (head i h)))) :
    Generated (file n (mark i (single c))) := clip g (.inside (.columns List.nil_prefix))

theorem crossing (nc : c ≠ .nil) (g : Generated (file (n+1) (extra c 1))) :
    Generated (file (n+1) (mark (n+3) (single c))) := by
  let t := chain 2 n (extra c 1)
  let a := single (head 1 t)
  let f : Focus := ⟨1,2+n+1,c,n+1,false⟩
  let v := file (n+1) (extra c 1)
  have q : Raw.fs v 1 = splice 0 v f 1 := by
    rw [Raw.fs,show v=one.snoc (head 1 t) by rw [show v=file _ _ by rfl,file,prepend_file],head,run,
      show 0+one.columns.length+1=2 by decide,show locate 2 t = _ from read_chain 2 n 1 nc]
    rfl
  have eq : Raw.fs v 1 = some (replace 0 0 (loop f a [] 0 1) (n+1) v) := by
    rw [q,splice,if_neg (by change ¬(1 ≤ 0 ∨ 2 < 1 ∨ 2+n+1 ≤ 1);omega)]
    rw [if_neg (by intro h;exact (by decide : (1:ℕ) ≠ 0) (by have := congrArg (fun b : Expr => b.columns.length) h.2.1;exact this))]
    rw [show (v.columns[f.root-0-1]?.getD .nil).entries = [] from rfl,retain];rfl
  have ct : Column.ofEntries c.entries = c := column_eq (entries_of_list _)
  have e : ∃ u, loop f a [] 0 1 = [c,head (n+3) u] := by
    refine ⟨replace 1 ((0+1)*(2+n+1-1)) [] n t,?_⟩
    rw [loop,prepend,if_neg (by simp [a,single])]
    simp only [f,Nat.zero_mul,Scope.low_zero,List.map_nil,List.append_nil,ct,a,single,head,replace,
      raise,raiseColumn,Expr.columns,List.nil_append,loop]
    simp [bump];omega
  obtain ⟨u,w⟩ := e
  rw [w,show v=file _ _ from rfl,extra,replace_file] at eq
  exact extcut _ _ _ (h:=u) (hit g eq)

theorem repeat_local (k p : ℕ) (x y : Expr) (f : Focus) (a : locate k x = some f)
    (b : f.special = false) (lr : k < f.root) (u : run k x 1 = some y)
    (E : Expr) (i : ℕ) (e : i+E.columns.length+1=k) :
    run i (E.snoc (head p x)) 1 = some (E.snoc (head p y)) := by
  rw [head,run,e,a];simp [b,lr,u,head]

theorem marked_run (n : ℕ) (h : Expr) :
    Raw.fs (file (n+1) (mark (n+3) (single (head (n+2) h)))) 1 =
      some (file (n+1) ((single (head (n+2) h)).snoc (head (n+2) (raise (n+3) 1 h)))) := by
  let x := mark (n+3) (single (head (n+2) h))
  let y := (single (head (n+2) h)).snoc (head (n+2) (raise (n+3) 1 h))
  have a : locate (n+2) x = some ⟨n+3,n+4,.nil,0,false⟩ := by
    simp [x,mark,single,head,locate,Expr.columns]
  have u : run (n+2) x 1 = some y := by
    simp [x,mark,single,head,run,locate,splice,Expr.columns,
      show n+3-(n+2)=1 by omega,show n+4-(n+3)=1 by omega]
    simp [Expr.ofColumns,Column.entries,retain,loop,prepend,replace,fixed0,Expr.columns,y,single,head]
    rfl
  have go (i l : ℕ) (e : i+l=n+2) :
      run i (chain i l x) 1 = some (chain i l y) ∧
      locate i (chain i l x) = some ⟨n+3,n+4,.nil,l,false⟩ := by
    induction l generalizing i with
    | zero => rw [chain,chain,show i=n+2 by omega];exact ⟨u,a⟩
    | succ l ih =>
      obtain ⟨d,h⟩ := ih (i+1) (by omega)
      rw [chain,chain]
      refine ⟨repeat_local _ _ _ _ _ h rfl (by dsimp;omega) d _ _ rfl,?_⟩
      rw [single,head,locate,show i+Expr.nil.columns.length+1=i+1 by rfl,h];rfl
  obtain ⟨p,w⟩ := go 2 n (by omega)
  change Raw.fs (file (n+1) x) 1 = some (file (n+1) y)
  rw [file,file,prepend_file,prepend_file]
  exact repeat_local _ _ _ _ _ w rfl (by dsimp;omega) p _ _ rfl

theorem double_local (i l : ℕ) (x : Expr) :
    let v := i+l+1
    let z := chain i (l+1) (mark v x)
    run i z 1 = some (chain i l (single ((head (i+l) x).snoc (i+l) x))) ∧
    locate i z = some ⟨v,v+x.columns.length+1,.nil,l+1,true⟩ := by
  induction l generalizing i with
  | zero =>
    dsimp only
    have t : locate (i+1) (mark (i+1) x) = some ⟨i+1,i+1+x.columns.length+1,.nil,0,true⟩ := by
      simp [mark,head,locate]
    simp only [chain,single,head,run,locate,show i+Expr.nil.columns.length+1=i+1 from rfl,t]
    exact ⟨rfl,rfl⟩
  | succ l ih =>
    dsimp only
    obtain ⟨u,a⟩ := ih (i+1)
    rw [show i+(l+1)=i+1+l by omega,chain,chain.eq_2 i _ l]
    simp only [single,head,run,locate,show i+Expr.nil.columns.length+1=i+1 from rfl,a,u]
    exact ⟨rfl,rfl⟩

theorem double_file (n : ℕ) (x : Expr) :
    Raw.fs (file (n+1) (mark (n+2) x)) 1 = some (file n (single ((head (n+1) x).snoc (n+1) x))) := by
  cases n with
  | zero =>
    have t : locate 2 (mark 2 x) = some ⟨2,2+x.columns.length+1,.nil,0,true⟩ := by simp [mark,head,locate]
    rw [Raw.fs,file,prepend_file,chain,head,run,show 0+one.columns.length+1=2 by decide,t];rfl
  | succ n =>
    obtain ⟨u,a⟩ := double_local 2 n x
    rw [show 2+n=n+2 by omega] at u a
    rw [Raw.fs,file,prepend_file,head,run,show 0+one.columns.length+1=2 by decide,a,file,prepend_file]
    simp [u,head]

theorem push_mark (g : Generated (file (n+1) (mark (n+2) x))) :
    Generated (file n (extra (head (n+1) x) 1)) := by
  have q := hit g (double_file n x)
  exact lower_parent (by simp [head]) le_rfl (clip q (.inside (.columns List.nil_prefix)))

theorem ascend (g : Generated (file (n+1) (mark (n+2) x))) :
    Generated (file 0 (extra (head 1 (chain 2 n x)) 1)) := by
  induction n generalizing x with
  | zero => rw [chain];exact push_mark g
  | succ n ih =>
    have a := crossing (by simp [head]) (push_mark g)
    have b := extcut _ _ _ (hit a (marked_run n x))
    have e (i k : ℕ) : chain i (k+1) x = chain i k (single (head (i+k) x)) := by
      induction k generalizing i with
      | zero => rfl
      | succ k ih => rw [chain,ih,chain.eq_2 i _ k,show i+1+k=i+(k+1) by omega]
    rw [e,show 2+n=n+2 by omega]
    exact ih b

theorem stair_eq (n i : ℕ) : chain i n .nil = stair i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [chain,stair,ih];rfl

theorem seed_control (n : ℕ) : Generated (file 0 (extra (head 1 (stair 2 n)) 1)) := by
  rw [←stair_eq]
  apply ascend
  refine ⟨n+2,?_⟩
  have eq (m i : ℕ) : chain i (m+1) .nil = chain i m (mark (i+m) .nil) := by
    induction m generalizing i with
    | zero => rfl
    | succ m ih => rw [chain,ih,chain.eq_2 i _ m,show i+1+m=i+(m+1) by omega]
  rw [limitChild,←stair_eq,eq (n+1),show 1+(n+1)=n+2 by omega];exact .refl

theorem block_double (h : Expr) :
    Raw.fs (file 0 (extra (head 1 h) 1)) 2 = some ((one.snoc (head 1 h)).snoc (head 2 (raise 1 1 h))) := by
  simp [Raw.fs,file,chain,extra,single,head,run,locate,splice,Expr.columns,one,
    Expr.ofColumns,retain,Column.entries,loop,prepend,replace,fixed0,raised,bump,Column.ofEntries]
  rfl

theorem block_return (h : Expr) :
    Raw.fs (mark 2 (one.snoc (head 1 h))) 1 = some ((one.snoc (head 1 h)).snoc (head 1 (raise 2 1 h))) := by
  simp [Raw.fs,mark,head,run,locate,splice,Expr.columns,one,
    Expr.ofColumns,retain,Column.entries,loop,prepend,replace,fixed0,Column.ofEntries]
  rfl

theorem duplicate (h : Expr) :
    Raw.fs (mark 1 (one.snoc (head 1 h))) 1 =
      some ((one.snoc (head 1 h)).append (raise 1 2 (one.snoc (head 1 h)))) := by
  simp [Raw.fs,mark,head,run,locate,splice,Expr.columns,one,
    Expr.ofColumns,retain,Column.entries,loop,prepend,replace,fixed0,bump,Column.ofEntries,
    raise,raiseColumn,Expr.append_snoc,Expr.append_nil]

theorem seeds_twice (n : ℕ) : Generated ((limitChild (n+1)).append (raise 1 2 (limitChild (n+1)))) := by
  let h := stair 2 n
  have u := hit (seed_control n) (block_double h)
  have v : Generated (mark 2 (one.snoc (head 1 h))) := generated u (Archive.atom u (.inside (.columns List.nil_prefix)))
  have t := hit v (block_return h)
  have s : Generated (mark 1 (one.snoc (head 1 h))) := generated t (Archive.atom t (.inside (.columns List.nil_prefix)))
  have eq : limitChild (n+1) = one.snoc (head 1 h) := by rw [limitChild,stair,Expr.append_snoc,Expr.append_nil];rfl
  rw [eq];exact hit s (duplicate h)

#print axioms seeds_twice
end R5Pos
