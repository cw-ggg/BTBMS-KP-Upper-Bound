import R5PosLimitOmega
/-! 同一个普通上界内，任意有限次重复 ω 步。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Limit
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower)
variable {x a b y h : Expr} {c : Column} {n v i j k : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}

def seed (n : ℕ) := (Iter.source n).snoc ((head 3 .nil).snoc 3 .nil)

theorem seed_std (n : ℕ) : Generated (seed n) := by
  let h := stair 2 (n+2)
  have a := Iter.base_gen (n+1)
  have b : Generated (Iter.base h (stair 4 2)) :=
    generated a (Archive.atom a (.inside (.inside (.inside (.columns List.nil_prefix)))))
  have r : Raw.fs (mark 4 (Iter.source n)) 1 = some ((Iter.source n).snoc (head 3 (stair 5 1))) := by
    simp [Raw.fs,Iter.source,Iter.base,head,pair,mark,run,one,locate,splice,Expr.columns,retain,Column.entries,loop,prepend,
      replace,fixed0,raise,raiseColumn,Expr.ofColumns,bump,Column.ofEntries,stair]
  have t : Raw.fs ((Iter.source n).snoc (head 3 (stair 5 1))) 1 = some (seed n) := rfl
  exact hit (hit (Iter.fourth_mark h b) r) t

noncomputable def chain (n : ℕ) : ℕ → Expr
  | 0 => Iter.source n
  | j+1 => high j (chain n j)

theorem props (w : GlobalWO) (n j : ℕ) : Solid (chain n j) ∧ (chain n j).columns.length = slot j+1 ∧
    (Iter.source n).columns <+: (chain n j).columns ∧ Lift w (1+ω*j) j (chain n j) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero,mul_zero,add_zero]
    refine ⟨Iter.source_solid n,rfl,List.prefix_refl _,?_⟩
    intro k b s p l x z e
    have t := Zeta.enumerate w 0 (n:=n) s p l x z e
    rw [F,Nat.cast_zero,zero_add] at t;exact t
  | succ j ih =>
    obtain ⟨s,l,p,h⟩ := ih
    rw [chain,Nat.cast_succ,mul_add,mul_one,←add_assoc]
    refine ⟨?_,?_,(p.trans (List.prefix_append ..)).trans (List.prefix_append ..),omega_step h s l le_rfl⟩
    · obtain ⟨a,e,t⟩ := (row_props (i:=j) s 1).1
      change Zeta.control j (chain n j) = _ at e
      refine ⟨a.snoc (head ((chain n j).columns.length+1) (stair ((chain n j).columns.length+2) 1)),
        by rw [high,e,Expr.append_snoc],?_⟩
      intro c m
      rcases List.mem_append.mp m with u|u
      · exact t _ u
      obtain rfl := List.mem_singleton.mp u;simp [head]
    simp only [high,Zeta.control,Expr.columns,List.length_append,List.length_singleton,l,slot];omega

theorem read (w : GlobalWO) (n m : ℕ) : Raw.fs (seed n) m = some (chain n m) := by
  let f : Focus := ⟨3,5,head 3 .nil,0,false⟩
  let a := (single (head 3 (stair 4 1))).snoc ((head 3 .nil).snoc 3 .nil)
  let L := loop f a [(1,.nil)]
  let W := fun j => [(head (slot j) .nil).snoc 1 .nil,head (slot j+2) (stair (slot j+3) 1)]
  have q (j k : ℕ) : L j (k+1) = W j ++ L (j+1) k := by
    unfold L;rw [loop,prepend,if_neg (by simp [a])]
    simp [f,a,head,single,raise,replace,TBMSY.Band.list_columns,Expr.columns,Column.entries,
      Column.ofEntries,raiseColumn,bump,raised,W,slot,stair]
    omega
  have t (j k : ℕ) : L j (k+1) = L j k ++ W (j+k) := by
    induction k generalizing j with
    | zero => rw [q];rfl
    | succ k ih => rw [q,q j k,ih,List.append_assoc,show j+1+k = j+(k+1) by omega]
  have y : Raw.fs (seed n) m = some (replace 0 0 (L 0 m) 0 (seed n)) := by
    simp [seed,Iter.source,Iter.base,pair,Raw.fs,one,head,run,locate,splice,Expr.columns,retain,
      Column.entries,Expr.ofColumns,TBMS.Native.cmp,expr_comparators,lexRun,raise]
    rfl
  have u : (chain n m).columns = (Iter.source n).columns ++ L 0 m := by
    clear y
    induction m with
    | zero => rw [show L 0 0 = [] from rfl,List.append_nil];rfl
    | succ m ih =>
      rw [chain,high,Zeta.control,Expr.columns,Expr.columns,(props w n m).2.1,ih,t]
      rw [List.append_assoc,List.append_assoc,Nat.zero_add];rfl
  rw [y,Option.some.injEq]
  apply cols_inj
  rw [seed,replace,fixed0,TBMSY.Band.list_columns,u]

theorem common (w : GlobalWO) (n : ℕ) (z : BTBMS.Std) (hz : enc z.val = seed n) (m : ℕ) :
    ∃ t : BTBMS.Std, rk w (point (n+2)) < rk w t ∧ rk w t ≤ rk w z ∧
      phi (1+ω*m) (rk w t) = rk w t := by
  have g := seed_std n
  have h := read w n (m+1)
  have t : Path (Zeta.control m (chain n m)) (enc z.val) := by
    rw [hz]
    exact (R4Prefix.columns (hit g h) (List.prefix_append ..)).tail ⟨by simp [seed],_,h⟩
  obtain ⟨s,l,p,e⟩ := props w n m
  obtain ⟨u,eu,a,f⟩ := witness e (List.prefix_refl _) s (k:=0) (by omega) z t
  refine ⟨u,Order.succ_le_iff.mp (lower_bound w (point (n+2)) u ?_ eu),a,f⟩
  rw [show enc (point (n+2)).val = limitChild (n+3) from enc_seed (n+3)]
  exact ((List.prefix_append ..).trans (List.prefix_append ..)).trans p

#print axioms common
end R5Pos.Limit
