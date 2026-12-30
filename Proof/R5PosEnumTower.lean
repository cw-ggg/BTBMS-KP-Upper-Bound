import R5PosEnumSeries
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
noncomputable section
namespace R5Pos.Enum
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
open Diag (ctrl)
open Fork (handle token)
variable {x a b y h : Expr} {c : Column} {n v i j k : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}

noncomputable def tower (i : ℕ) (a : Expr) : ℕ → Expr
  | 0 => a
  | j+1 => cap (i+j) (i+j+1) (tower i a j)

def double (i : ℕ) (a : Expr) := a.snoc (pile (slot i) 2)

theorem tower_props (f : ℕ → Base) (step : ∀ j, f (j+1) = (f j).next)
    (ini : Lift (f 0).fn w i a) (s : Solid a) (l : a.columns.length = slot i+1) (j : ℕ) :
    Solid (tower i a j) ∧ (tower i a j).columns.length+1 = slot (i+j+1) ∧
    Lift (f j).fn w (i+j) (tower i a j) := by
  induction j with
  | zero => exact ⟨s,by rw [tower,l];unfold slot;omega,fun t => ini t⟩
  | succ j ih =>
    obtain ⟨p,r,h⟩ := ih
    rw [tower,step]
    refine ⟨?_,?_,promote (F:=f j) h p r (by omega)⟩
    · obtain ⟨b,e,t⟩ := (row_props (i:=i+j) p 1).1
      change ctrl (slot (i+j)) (tower i a j) = _ at e
      refine ⟨b.snoc (head (slot (i+j+1)) (token (slot (i+j+1)+1))),by rw [cap,e,Expr.append_snoc],?_⟩
      intro c m
      rcases List.mem_append.mp m with u|u
      · exact t _ u
      obtain rfl := List.mem_singleton.mp u;simp [head]
    simp only [cap,ctrl,Expr.columns,List.length_append,List.length_singleton,slot];unfold slot at r;omega

def cell (q i : ℕ) (b : Expr) := (ctrl q b).snoc (head (slot i) (token (slot i+1)))

theorem tower_read (q : ℕ) (l : b.columns.length+1=slot i) (m : ℕ) :
    Raw.fs (double i (cell q i b)) m = some (tower i (cell q i b) m) := by
  let r := slot i
  let c := (head q .nil).snoc 1 .nil
  let d := head r (token (r+1))
  let f : Focus := ⟨r,r+2,head r .nil,0,false⟩
  let a := (single d).snoc ((head r .nil).snoc r .nil)
  let L := loop f a [(1,.nil)]
  let W := fun j => [(head (slot (i+j)) .nil).snoc 1 .nil,head (slot (i+j)+2) (token (slot (i+j)+3))]
  have recL (j k : ℕ) : L j (k+1) = W j ++ L (j+1) k := by
    unfold L;rw [loop,prepend,if_neg (by simp [a])]
    simp [f,a,d,head,single,raise,replace,TBMSY.Band.list_columns,Expr.columns,Column.entries,
      Column.ofEntries,raiseColumn,bump,raised,W,r,token,show 1 < slot i by unfold slot;omega,
      show slot (i+j) = slot i+j*2 by unfold slot;omega]
    all_goals omega
  have t (j k : ℕ) : L j (k+1) = L j k ++ W (j+k) := by
    induction k generalizing j with
    | zero => rw [recL];rfl
    | succ k ih => rw [recL,recL j k,ih,List.append_assoc,show j+1+k = j+(k+1) by omega]
  let z := double i (cell q i b)
  have y : Raw.fs z m = some (replace 0 0 (L 0 m) 0 z) := by
    have len : (cell q i b).columns.length=r+1 := by simp [cell,ctrl,Expr.columns,l,r]
    have eq : z.columns = b.columns ++ c :: a.columns := by
      simp [z,double,pile,cell,ctrl,Expr.columns,c,a,d,r,single,head]
    rw [show z=double i (cell q i b) from rfl,double,pile,Raw.fs,run,Nat.zero_add,len,locate]
    change splice 0 z f m = _
    rw [splice,if_neg (by simp only [f,z,double,Expr.columns,List.length_append,List.length_singleton,len];omega)]
    dsimp only [f]
    change b.columns.length+1=r at l
    rw [eq,Nat.sub_zero,show r-1=b.columns.length by omega,List.getElem?_append_right le_rfl,List.drop_append,
      List.drop_eq_nil_of_le (by omega),show r-b.columns.length=1 by omega,List.nil_append,List.drop_succ_cons,
      List.drop_zero,show Expr.ofColumns a.columns = a from cols_inj (TBMSY.Band.list_columns _),
      if_neg (by simp [a])]
    simp [c,head,Column.entries,retain,TBMS.Native.cmp,expr_comparators,lexRun,raise,Expr.columns]
    rfl
  have u : (tower i (cell q i b) m).columns = (cell q i b).columns ++ L 0 m := by
    clear y
    induction m with
    | zero => rw [show L 0 0 = [] from rfl,List.append_nil];rfl
    | succ m ih =>
      rw [tower,cap,ctrl,Expr.columns,Expr.columns,ih,t]
      rw [List.append_assoc,List.append_assoc,Nat.zero_add,show slot (i+m+1) = slot (i+m)+2 by unfold slot;omega];rfl
  rw [y,Option.some.injEq]
  apply cols_inj
  rw [show z=double i (cell q i b) from rfl,double,replace,fixed0,TBMSY.Band.list_columns,u]

theorem inherit_seq (f : ℕ → Base) (st : ∀ j, f (j+1) = (f j).next) {α : Ordinal.{0}}
    (l : i ≤ j) (h : (f j).diagonal α = α) : (f i).diagonal α = α := by
  induction l with
  | refl => exact h
  | @step j _ ih =>
    rw [st] at h
    have r : Ordinal.deriv (f j).diagonal α = α := down (F:=(f j).next) h
    exact ih ((congrArg (f j).diagonal r.symm).trans ((Ordinal.deriv_fp (f j).continuous α).trans r))

theorem double_fixed (f : ℕ → Base) (st : ∀ j, f (j+1) = (f j).next) (q : ℕ)
    (ini : Lift (f 0).fn w i (cell q i b)) (s : Solid (cell q i b))
    (l : b.columns.length+1=slot i) (z : BTBMS.Std) (e : enc z.val = double i (cell q i b)) (j : ℕ) :
    (f j).diagonal (rk w z) = rk w z := by
  letI := w
  choose a u using children z
  have t (m : ℕ) : enc (a m).val = tower i (cell q i b) m := Option.some.inj ((u m).symm.trans (by rw [e,tower_read q l]))
  apply le_antisymm _ (f j).strict.le_apply
  rw [limit_eq w z (show enc z.val = (cell q i b).snoc ((head (slot i) .nil).snoc (slot i) .nil) from e) a u,(f j).continuous.map_iSup Ordinal.bddAbove_of_small]
  apply Ordinal.iSup_le
  intro m
  have p : (tower i (cell q i b) m).columns <+: (tower i (cell q i b) (m+j+1)).columns := by
    induction j with
    | zero => rw [tower];exact (List.prefix_append ..).trans (List.prefix_append ..)
    | succ j ih =>
      rw [tower]
      exact (ih.trans (List.prefix_append ..)).trans (List.prefix_append ..)
  have h : rk w (a m) ≤ rk w (a (m+j+1)) := path_le w _ _ (R4Prefix.columns (generated_of_std (a _).property)
    (by rw [t,t];exact p))
  obtain ⟨s,l,b⟩ := tower_props f st ini s (by simp [cell,ctrl,Expr.columns,l]) (m+j)
  have fp := local_fixed (F:=f (m+j)) b s l (by omega) (z:=a (m+j+1)) (by rw [t,tower])
  exact (((f j).continuous.monotone h).trans_eq (inherit_seq f st (i:=j) (j:=m+j) (by omega) fp)).trans
    (Ordinal.le_iSup _ (m+j+1))

#print axioms double_fixed
end R5Pos.Enum
