import R5PosForkGraph
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Fork
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep Zeta Limit
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower)
variable {x a b y h : Expr} {c : Column} {m n v i j k r q : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}
open OneY.PairPTO

def stub (j : ℕ) (a h : Expr) := (pair a).snoc (head (slot j) h)

theorem pair_path (len : a.columns.length+1=slot j) (pre : (stub j a h).columns <+: b.columns) (g : Generated (mark (slot j) b)) :
    Path (pair (pair b)) (mark (slot j) b) ∧ Path (pair b) (mark (slot j) b) := by
  obtain ⟨z,e⟩ := pre
  let d := head (slot j) h
  let y := Expr.ofColumns z
  let x := (single d).append y
  let c := (head 1 .nil).snoc 1 .nil
  have hh : b = (a.snoc c).append x := by
    apply cols_inj
    rw [←e,stub,Expr.columns,Expr.columns_append,show x=_ from rfl,Expr.columns_append,show y=_ from rfl,
      TBMSY.Band.list_columns,List.append_assoc];rfl
  have u := splice_one (c:=c) (d:=.nil) a x len c.entries (by simp [c,head,Column.entries,retain])
  dsimp only at u
  rw [←hh,show Column.ofEntries _ = c by simp [Column.entries,c,head,raise,Column.ofEntries]] at u
  have l : b.columns.length+1 = slot j+(x.columns.length+1) := by
    rw [hh,Expr.columns_append,List.length_append,Expr.columns,List.length_append,List.length_singleton,len,Nat.add_assoc (slot j)]
  have t : Path ((pair b).snoc (raiseColumn (slot j) (x.columns.length+1) d)) (mark (slot j) b) := by
    apply Relation.ReflTransGen.tail _ (show Raw.Step _ (mark (slot j) b) from ⟨by simp [mark],1,u⟩)
    apply R4Prefix.columns (hit g u)
    rw [Expr.columns,Expr.columns_append (b.snoc c),raised_columns,show x=_ from rfl,Expr.columns_append,List.map_append,
      ←List.append_assoc]
    exact List.prefix_append ..
  have p : Path (mark (b.columns.length+1) (pair b)) _ :=
    Archive.atom (generated g t) (by rw [l,show d=head (slot j) h from rfl,head,raiseColumn];simp only [bump,lt_self_iff_false,if_false];exact .inside (.columns List.nil_prefix))
  exact ⟨(Relation.ReflTransGen.single (show Raw.Step _ _ from ⟨by simp [mark],1,Iter.second b⟩)).trans (p.trans t),
    (R4Prefix.columns (generated g t) (List.prefix_append ..)).trans t⟩

theorem initial (w : GlobalWO) (prf : (handle n).columns <+: a.columns)
    (len : a.columns.length+1=slot j) (x : Expr) : Lift w 1 j (stub j a x) := by
  letI := w
  let seed := point (n+2)
  have h : enc seed.val = Diag.base n := enc_seed (n+3)
  have l : 0 < rk w seed := bot_le.trans_lt (show rk w (point 0) < rk w seed from
    (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr (seed_strict (by omega : 1<n+3)))
  apply lift_of_marker one_ne_zero
  · intro z hz
    obtain ⟨b,t,u⟩ := pair_bound (k:=0) w seed (by rw [h];exact solid_row (n+1) 0) l (by rw [h];rfl)
      (by rw [h];exact pair_std _)
    rw [OrdinalBridge.TbmsLower.phi_one]
    apply Iter.eps_zero.trans (u.trans _)
    apply path_le;apply R4Prefix.columns (generated_of_std z.property)
    rw [t,h,hz];exact ((List.prefix_append ..).trans prf).trans ((List.prefix_append ..).trans (List.prefix_append ..))
  intro u z pre p hz
  have g := generated_of_std z.property
  rw [hz] at g
  obtain ⟨v,t⟩ := pair_path len pre g
  rw [←show enc z.val=mark (slot j) (enc u.val) from hz] at v t
  rw [←hz] at g
  have pos : 0 < rk w u := l.trans_le (path_le _ _ _ (R4Prefix.columns (generated_of_std u.property)
    (by rw [h];exact (((List.prefix_append ..).trans (List.prefix_append ..)).trans prf).trans (((List.prefix_append ..).trans (List.prefix_append ..)).trans pre))))
  have aux {d : ℕ} (b : BTBMS.Std) (l : rk w u ≤ rk w b) (m : Solid (enc b.val))
      (t : (enc b.val).columns.length = (d+1)*2) (q : Path (pair (enc b.val)) (enc z.val)) :
      Ordinal.nfpFamily (lower 1) (Order.succ (rk w u)) ≤ rk w z := by
    obtain ⟨y,e,i⟩ := pair_bound w b m (pos.trans_le l) t (generated g q)
    apply le_trans _ ((Iter.above_mono l).trans (i.trans (path_le w _ _ (by rw [e];exact q))))
    apply Ordinal.nfpFamily_le_fp (fun j => (phi_normal _).monotone) (Order.succ_le_iff.mpr (epsilonAbove_lt _))
    intro j
    rw [Order.lt_one_iff.mp (show j.val < 1 from j.property),phi,if_pos rfl,epsilonAbove_fixed]
  have len : 4 ≤ (enc u.val).columns.length := prf.length_le.trans ((List.prefix_append ..).trans ((List.prefix_append ..).trans pre)).length_le
  by_cases parity : (enc u.val).columns.length % 2 = 0
  · exact aux (d:=(enc u.val).columns.length / 2 - 1) u le_rfl p (by omega) t
  obtain ⟨b,f,e⟩ := (generated_iff _).mp (generated g t)
  let y : BTBMS.Std := ⟨b,f⟩
  have ey : enc y.val = pair (enc u.val) := e
  have ll : rk w u ≤ rk w y := by
    apply path_le;apply R4Prefix.columns (generated_of_std y.property)
    rw [ey,pair,Expr.columns];exact List.prefix_append ..
  exact aux (d:=(enc u.val).columns.length / 2) y ll (by rw [ey];exact Iter.pair_solid p)
    (by rw [ey,pair,Expr.columns,List.length_append,List.length_singleton];omega) (by rw [ey];exact v)

#print axioms initial
end R5Pos.Fork
