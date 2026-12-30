import R5PosDiagDress
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
namespace R5Pos.Vertical
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
open OrdinalBridge.TbmsLower (phi phi_normal phi_pos_eq lower)
variable {x a b y h : Expr} {c : Column} {m n v i j k r q : ℕ} {w : GlobalWO} {θ : Ordinal.{0}}

def col (v : ℕ) : Column → Column
  | .nil => head v .nil
  | .snoc c u h => raiseColumn 0 v (c.snoc u h)

def image (v : ℕ) (x : Expr) := Expr.ofColumns (x.columns.map (col v))

theorem cols (v : ℕ) (x : Expr) : (image v x).columns = x.columns.map (col v) := TBMSY.Band.list_columns _

theorem app (v : ℕ) (x : Expr) (c : Column) : image v (x.snoc c) = (image v x).snoc (col v c) := by
  apply cols_inj;rw [cols,Expr.columns,List.map_append,Expr.columns,cols];rfl

mutual
  theorem compose (x : Expr) (n : ℕ) (l : r ≤ v) : raise r n (raise 0 v x) = raise 0 (v+n) x := by
    cases x with
    | nil => rfl
    | snoc x c => rw [raise,raise,compose x _ l,compose_c c _ l,raise]
  theorem compose_c (c : Column) (n : ℕ) (l : r ≤ v) :
      raiseColumn r n (raiseColumn 0 v c) = raiseColumn 0 (v+n) c := by
    cases c with
    | nil => rfl
    | snoc c u h =>
      rw [raiseColumn,raiseColumn,compose h _ l,compose_c c _ l,raiseColumn]
      simp only [bump,Nat.not_lt_zero,if_false,show ¬u+v<r by omega,Nat.add_assoc]
end

theorem shift (x : Expr) (d : ℕ) (l : r ≤ v) : raise r d (image v x) = image (v+d) x := by
  apply cols_inj
  rw [raised_columns,cols,cols,List.map_map]
  apply List.map_congr_left
  intro c _
  cases c with
  | nil => simp [col,head,raiseColumn,raise,bump,Nat.not_lt.mpr l]
  | snoc c u h => exact compose_c _ d l

theorem base_step (g : Generated (x.snoc (c.snoc v h))) (u : Raw.fs (x.snoc (c.snoc v h)) n = some y) :
    run 2 (image 2 (x.snoc (c.snoc v h))) n = some (image 2 y) := by
  have eq (x : Expr) : image 2 x = Vertical.dress x := by
    have e : col 2 = Vertical.dc := by funext c;cases c <;> rfl
    rw [image,Vertical.dress,e]
  rw [eq,eq]
  have f := last_fits (ok_snoc.mp (generated_ok g)).2
  apply remove (k:=0) (b:=one.snoc .nil) rfl (live_step rfl (guard_zero g) u) f.1
  intro t p
  obtain ⟨s,T,a,_⟩ := found f.2.2.2.2 p
  exact (last_fits (at_site a f.2.2.2.2)).1

theorem run_image (g : Generated (x.snoc (c.snoc v h))) (u : Raw.fs (x.snoc (c.snoc v h)) n = some y)
    (i : ℕ) : run (i*2+2) (image (i*2+2) (x.snoc (c.snoc v h))) n = some (image (i*2+2) y) := by
  induction i with
  | zero => exact base_step g u
  | succ i ih =>
    have q := run_sh _ (by rw [app];simp) .nil _ _ (i*2+2+2) n rfl ih
    rw [nil_app,nil_app,sh,shift _ _ (by omega),shift _ _ (by omega)] at q
    rw [Nat.succ_mul];exact q

theorem outside (g : Generated (x.snoc (c.snoc v h))) (u : Raw.fs (x.snoc (c.snoc v h)) n = some y)
    (i : ℕ) (len : b.columns.length+1=i*2+2) (r : ℕ) :
    Raw.fs (b.snoc (head r (image (i*2+2) (x.snoc (c.snoc v h))))) n =
      some (b.snoc (head r (image (i*2+2) y))) := by
  have f := last_fits (ok_snoc.mp (generated_ok g)).2
  have pv : 0 < v := f.1
  have z := run_image g u i
  let d := i*2+2
  have l : ∃ t, locate d (image d (x.snoc (c.snoc v h))) = some t ∧ d < t.root ∧ ¬ (t.special = true ∧ t.level = 0) := by
    rw [app,col,raiseColumn,locate,cols,List.length_map]
    cases e : locate (d+x.columns.length+1) (raise 0 d h) with
    | none => exact ⟨_,rfl,by simp [bump];omega⟩
    | some t =>
      refine ⟨_,rfl,?_,by simp [Raw.above]⟩
      have r0 := Iter.loc_floor h (0+x.columns.length+1) (i+1) (by omega) (by
        intro a p
        obtain ⟨s,T,w,_⟩ := found f.2.2.2.2 p
        exact (last_fits (at_site w f.2.2.2.2)).1)
      rw [Nat.succ_mul,zero_add,←Nat.add_assoc] at r0
      exact r0 t e
  obtain ⟨t,q,p,a⟩ := l
  rw [head,Raw.fs,run,Nat.zero_add,len,q]
  unfold d at p; simp [a,p,z,head]

#print axioms outside
end R5Pos.Vertical
