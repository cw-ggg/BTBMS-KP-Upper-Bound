import R5PosDeepLimit
/-! 将空列改为单个指向第三列的裸头。移去偶数列临时前缀后再施加平移。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
namespace R5Pos.Iter
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open TBMSY.BTBMS.NER.Raw.Scope R4Validity R5AdmissibleDomain Deep
open scoped Ordinal
open OneY.PairPTO
variable {x b y h : Expr} {c : Column} {n v k : ℕ} {f : Focus}

theorem cancel (e : b.append x = b.append y) : some x = some y := by
  have r := congrArg Expr.columns e
  rw [Expr.columns_append,Expr.columns_append] at r
  exact congrArg some (cols_inj (List.append_cancel_left r))

theorem remove_splice (len : b.columns.length = k) (nx : x ≠ .nil) (pos : k < f.root)
    (w : splice 0 (b.append x) f n = some (b.append y)) : splice k x f n = some y := by
  rw [splice,Expr.columns_append,List.length_append,len] at w
  rw [splice]
  split at w
  · contradiction
  rw [if_neg (by omega)]
  rw [Nat.sub_zero,List.getElem?_append_right (by omega),List.drop_append,
    List.drop_eq_nil_of_le (by omega),List.nil_append,len,show f.root-1-k=f.root-k-1 by omega] at w
  dsimp only at w ⊢
  split at w
  · contradiction
  rename_i u
  rw [if_neg u]
  have a (l : List Column) (d : ℕ) : replace 0 0 l d (b.append x) = b.append (replace 0 0 l d x) := by
    cases x with
    | nil => contradiction
    | snoc p c =>
      rw [Expr.append_snoc]
      cases d with
      | zero => apply cols_inj;simp only [replace,fixed0,TBMSY.Band.list_columns,Expr.columns_append,List.append_assoc]
      | succ d => cases c <;> simp [replace,fixed0,Expr.append_snoc]
  rw [a] at w
  exact cancel (Option.some.inj w)

theorem remove (len : b.columns.length = k+2) (w : Raw.fs (extend b (x.snoc (c.snoc v h))) n = some (extend b y))
    (pv : k < v) (pos : ∀ g, locate (k+x.columns.length+1) h = some g → k < g.root) : run (k+2) (dress (x.snoc (c.snoc v h))) n = some (dress y) := by
  let t := dress (x.snoc (c.snoc v h))
  have nt : t ≠ .nil := by simp [t,ds]
  change run 0 (b.append t) n = some (b.append (dress y)) at w
  have e : t = (dress x).snoc ((sc c).snoc (v+2) (sh h)) := ds x _
  let i := k+2 + (dress x).columns.length + 1
  rw [e,Expr.append_snoc,run,Expr.columns_append,List.length_append,len,Nat.zero_add] at w
  change run (k+2) t n = _
  rw [e,run]
  cases q : locate (k+2+(dress x).columns.length+1) (sh h) with
  | none =>
    rw [q] at w
    simp only at w ⊢
    rw [← e]
    rw [← Expr.append_snoc,←e] at w
    exact remove_splice len nt (f:=⟨v+2,i,sc c,0,false⟩) (by dsimp;omega) w
  | some f =>
    rw [q] at w
    simp only at w ⊢
    split at w
    · rename_i a;rw [if_pos a]
      rw [←Expr.append_snoc] at w
      exact cancel (Option.some.inj w)
    rename_i a;rw [if_neg a]
    split at w
    · rename_i u;rw [if_pos u]
      obtain ⟨z,l,r⟩ := Option.map_eq_some_iff.mp w
      rw [l,Option.map_some]
      rw [←Expr.append_snoc] at r
      exact cancel r
    rw [← e]
    rename_i u;rw [if_neg u]
    rw [←Expr.append_snoc,←e] at w
    rw [show k+2+(dress x).columns.length+1 = k+(dress x).columns.length+1+2 by omega,loc_sh _ _ (by omega)] at q
    obtain ⟨g,l,rfl⟩ := Option.map_eq_some_iff.mp q
    rw [dressed,List.length_map] at l
    have gp := pos g l
    exact remove_splice len nt (f:=above (move g)) (by dsimp [above,move];omega) w

def image (b x : Expr) := b.append (sh (dress x))

def place (k : ℕ) (b x : Expr) := image b (raise 0 (k*2) x)

theorem loc_floor (h : Expr) (i k : ℕ) (p : 0 < i)
    (u : ∀ f, locate i h = some f → 0 < f.root) :
    ∀ f, locate (k*2+i) (raise 0 (k*2) h) = some f → k*2 < f.root := by
  induction k with
  | zero => rw [Nat.zero_mul,fixed0,Nat.zero_add];exact u
  | succ k ih =>
    intro f q
    rw [Nat.succ_mul,←Tower.shift_twice,show k*2+2+i=k*2+i+2 by omega,loc_sh _ _ (by omega)] at q
    obtain ⟨a,e,rfl⟩ := Option.map_eq_some_iff.mp q
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_right (ih _ e) 2

theorem step (len : b.columns.length = k*2+4) (g : Generated (x.snoc (c.snoc v h)))
    (w : Raw.fs (x.snoc (c.snoc v h)) n = some y) :
    Raw.fs (place k b (x.snoc (c.snoc v h))) n = some (place k b y) := by
  let d := Expr.ofColumns (List.replicate (k*2+2) .nil)
  have l : d.columns.length = k*2+2 := by simp [d,TBMSY.Band.list_columns]
  have t := even_step (k:=k) (b:=d) (by omega) g w
  have fit := last_fits (ok_snoc.mp (generated_ok g)).2
  have pv : 0 < v := fit.1
  rw [place,place,raise,raiseColumn]
  rw [weave,weave,raise,raiseColumn] at t
  apply run_sh _ (by rw [ds];simp) _ _ (k*2+2) 0 n (by omega)
  apply remove l t (by simp [bump];omega)
  rw [raise_len,show k*2+x.columns.length+1=k*2+(0+x.columns.length+1) by omega]
  apply loc_floor _ _ _ (by omega)
  intro f p
  obtain ⟨s,T,u,_⟩ := found fit.2.2.2.2 p
  exact (last_fits (at_site u fit.2.2.2.2)).1
end R5Pos.Iter
