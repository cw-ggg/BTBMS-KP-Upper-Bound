import R5PosUniformPromote
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000
noncomputable section
namespace R5Pos.Uniform
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R5AdmissibleDomain Deep Zeta
open R4Validity hiding frame
open scoped Ordinal
open Diag (ctrl)
open Fork (handle token)
open Vertical (image shift app col)
open Enum (Lift Base)
open Closure (pack pad frame bunch frame_solid snoc_solid start child advance_path pad_solid pad_len pad_ext first reach price)
variable {x a b y h k : Expr} {c : Column} {m n v i j r q : ℕ} {w : GlobalWO} {θ α β : Ordinal.{0}}
open Enum (double)

noncomputable def tower (i : ℕ) (a : Expr) : ℕ → Expr
  | 0 => a
  | m+1 => cap (slot (i+2*m)) (i+2*m+2) (tower i a m)

theorem tower_read (q : ℕ) (l : b.columns.length+1=slot i) (m : ℕ) :
    Raw.fs (double i (cap q i b)) m = some (tower i (cap q i b) m) := by
  let r := slot i
  let c := (head q .nil).snoc 1 .nil
  let d := body r
  let f : Focus := ⟨r,r+4,head r .nil,0,false⟩
  let a := d.snoc ((head r .nil).snoc r .nil)
  let L := loop f a [(1,.nil)]
  let W := fun j => (head (slot (i+2*j)) .nil).snoc 1 .nil :: (body (slot (i+2*j)+4)).columns
  have recL (j k : ℕ) : L j (k+1) = W j ++ L (j+1) k := by
    unfold L;rw [loop,prepend,if_neg (by simp [a])]
    simp [f,a,d,body,frame,head,single,raise,replace,TBMSY.Band.list_columns,Expr.columns,Column.entries,
      Column.ofEntries,raiseColumn,bump,raised,W,r,token,show 1 < slot i by unfold slot;omega,
      show slot (i+2*j) = slot i+j*4 by unfold slot;omega]
    all_goals omega
  have t (j k : ℕ) : L j (k+1) = L j k ++ W (j+k) := by
    induction k generalizing j with
    | zero => rw [recL];rfl
    | succ k ih => rw [recL,recL j k,ih,List.append_assoc,show j+1+k = j+(k+1) by omega]
  let z := double i (cap q i b)
  have y : Raw.fs z m = some (replace 0 0 (L 0 m) 0 z) := by
    have len : (cap q i b).columns.length=r+3 := by simp [cap,frame,ctrl,Expr.columns,l,r]
    have eq : z.columns = b.columns ++ c :: a.columns := by
      simp [z,double,pile,cap,frame,ctrl,Expr.columns,c,a,d,r,body,head]
    rw [show z=double i (cap q i b) from rfl,double,pile,Raw.fs,run,Nat.zero_add,len,locate]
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
  have u : (tower i (cap q i b) m).columns = (cap q i b).columns ++ L 0 m := by
    clear y
    induction m with
    | zero => rw [show L 0 0 = [] from rfl,List.append_nil];rfl
    | succ m ih =>
      rw [tower,←body_eq,Expr.columns_append,ctrl,Expr.columns,ih,t]
      rw [List.append_assoc,List.append_assoc,Nat.zero_add,show slot (i+2*m+2) = slot (i+2*m)+4 by unfold slot;omega];rfl
  rw [y,Option.some.injEq]
  apply cols_inj
  rw [show z=double i (cap q i b) from rfl,double,replace,fixed0,TBMSY.Band.list_columns,u]

theorem down_seq (f : ℕ → Scale) (st : ∀ j, f (j+1) = (f j).next)
    (l : i ≤ j) (h : (f j).firstVal α = α) : (f i).firstVal α = α := by
  induction l with
  | refl => exact h
  | @step j _ ih => rw [st] at h;exact ih ((f j).inherit h)

theorem tower_props (f : ℕ → Scale) (st : ∀ j, f (j+1) = (f j).next) (ini : Lift ((f n).H 0).fn w i a) (s : Solid a) (l : a.columns.length = slot i+3) (j : ℕ) :
    Solid (tower i a j) ∧ (tower i a j).columns.length+1 = slot (i+2*j+2) ∧
    Lift ((f (n+j)).H 0).fn w (i+2*j) (tower i a j) := by
  induction j with
  | zero => exact ⟨s,by rw [tower,l];unfold slot;omega,by simp only [tower,Nat.mul_zero,Nat.add_zero];exact ini⟩
  | succ j ih =>
    obtain ⟨p,r,h⟩ := ih
    rw [tower,show i+2*(j+1)=i+2*j+2 by omega,←Nat.add_assoc n j 1,st]
    refine ⟨cap_solid _ _ p,?_,(f (n+j)).promote h p r (by omega)⟩
    simp only [cap,frame,ctrl,Expr.columns,List.length_append,List.length_singleton,slot];unfold slot at r;omega

theorem tower_prefix (i : ℕ) (a : Expr) (m j : ℕ) : (tower i a m).columns <+: (tower i a (m+j+1)).columns := by
  induction j with
  | zero => rw [tower];exact cap_prefix ..
  | succ j ih => rw [tower];exact ih.trans (cap_prefix ..)

theorem double_fixed (f : ℕ → Scale) (st : ∀ j, f (j+1) = (f j).next) (ini : Lift ((f n).H 0).fn w i (cap q i b)) (s : Solid b)
    (l : b.columns.length+1=slot i) (z : BTBMS.Std) (e : enc z.val = double i (cap q i b)) (j : ℕ) :
    (f j).firstVal (rk w z) = rk w z := by
  letI := w
  choose a u using children z
  have t (m : ℕ) : enc (a m).val = tower i (cap q i b) m := Option.some.inj ((u m).symm.trans (by rw [e,tower_read q l]))
  apply le_antisymm _ (f j).first_strict.le_apply
  rw [limit_eq w z (show enc z.val = (cap q i b).snoc ((head (slot i) .nil).snoc (slot i) .nil) from e) a u,
    (f j).first_normal.map_iSup Ordinal.bddAbove_of_small]
  apply Ordinal.iSup_le
  intro m
  have h : rk w (a m) ≤ rk w (a (m+j+1)) := path_le w _ _ (R4Prefix.columns (generated_of_std (a _).property)
    (by rw [t,t];exact tower_prefix ..))
  obtain ⟨p,r,y⟩ := tower_props f st ini (cap_solid _ _ s) (by simp [cap,frame,ctrl,Expr.columns,l]) (m+j)
  have fp := (f (n+(m+j))).local_fixed (z:=a (m+j+1))
    (.inr ⟨i+2*(m+j),rfl,by omega⟩) p r ((f (n+(m+j))).cell_lift y p r (by omega)) (by rw [t,tower])
  exact (((f j).first_normal.monotone h).trans_eq (down_seq f st (i:=j) (j:=n+(m+j)) (by omega) fp)).trans
    (Ordinal.le_iSup _ (m+j+1))

#print axioms tower_read
#print axioms double_fixed
end R5Pos.Uniform
