import R5PosPrincipal

/-! 任意有限个独立副本共用一个实际的普通控制式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
namespace R5Pos
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw R4Prefix TBMS.Geometry
open R5AdmissibleDomain R4Validity
open scoped Ordinal

def control (n : ℕ) := mark 1 (one.snoc (head 1 (stair 2 n)))

theorem control_std (n : ℕ) : Generated (control n) := by
  let h := stair 2 n
  have u := hit (seed_control n) (block_double h)
  have v : Generated (mark 2 (one.snoc (head 1 h))) := generated u (Archive.atom u (.inside (.columns List.nil_prefix)))
  have t := hit v (block_return h)
  exact generated t (Archive.atom t (.inside (.columns List.nil_prefix)))

noncomputable def tiles (n : ℕ) : ℕ → Expr
  | 0 => .nil
  | j+1 => into n (tiles n j)

def piece (n j : ℕ) := head (1+j*2) (raise 1 (j*2) (stair 2 n))

theorem piece_sh (n j : ℕ) : sc (piece n j) = piece n (j+1) := by
  have e (i n : ℕ) (p : 0 < i) : sh (raise 1 (j*2) (stair i n)) = raise 1 ((j+1)*2) (stair i n) := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      simp only [stair,sh,raise,raiseColumn,bump,show ¬ i < 1 by omega,Nat.not_lt_zero,if_false,
        show i+j*2+2 = i+(j+1)*2 by omega]
      rw [show raise 0 2 _ = _ from ih (i+1) (by omega)]
  simp only [piece,sc,head,raiseColumn,bump,Nat.not_lt_zero,if_false,show 1+j*2+2=1+(j+1)*2 by omega]
  rw [show raise 0 2 _ = _ from e 2 n (by decide)]

noncomputable def copies (n : ℕ) : ℕ → ℕ → List Column
  | _,0 => []
  | j,m+1 => .nil :: piece n j :: copies n (j+1) m

theorem mapped (n j m : ℕ) : (copies n j m).map sc = copies n (j+1) m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => rw [copies,copies,List.map_cons,List.map_cons,piece_sh,ih];rfl

theorem tile_cols (n m : ℕ) : (tiles n m).columns = copies n 0 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [tiles,into,Expr.columns_append,sh,raised_columns,ih,mapped,copies]
    simp [piece,fixed0,limitChild,stair,one,Expr.columns,head]

theorem control_children (n m : ℕ) : Raw.fs (control n) m = some (tiles n (m+1)) := by
  let h := stair 2 n
  let a := mark 1 (single (head 1 h))
  let f : Focus := ⟨1,3,.nil,0,false⟩
  have q (j k : ℕ) : loop f a [] j k = copies n (j+1) k := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [loop,ih,copies,prepend,if_neg (by simp [a,mark])]
      simp [f,a,mark,replace,head,single,raise,raiseColumn,bump,TBMSY.Band.list_columns,
        Expr.columns,piece,h,Column.entries,Column.ofEntries]
  have x : Raw.fs (control n) m = some (replace 0 0 (loop f a [] 0 m) 0 (control n)) := by
    simp [control,Raw.fs,mark,one,head,run,locate,splice,Expr.columns,retain,Column.entries,Expr.ofColumns]
    rfl
  rw [x,q,Option.some.injEq]
  apply Scope.cols_inj
  rw [control,mark,replace,fixed0,TBMSY.Band.list_columns,tile_cols,copies]
  simp [piece,fixed0,head,one,Expr.columns]

theorem between (w : GlobalWO) (x y : BTBMS.Std) (l : y.val < x.val) : Path (enc y.val) (enc x.val) := by
  apply Relation.TransGen.to_reflTransGen
  apply reachable _ (generated_of_std x.property) (generated_of_std y.property) ((lt_iff _ _).mpr l)
  obtain ⟨m,b⟩ := cofinal x
  have a := (local_iff_stop _).mp ((global_iff.mp w) m)
  rw [←enc_seed] at a
  have u := reachable a (generated_of_std (.seed _)) (generated_of_std x.property) ((lt_iff _ _).mpr b)
  exact a.inv_of_transGen u

theorem lifted (w : GlobalWO) (n : ℕ) (x z : BTBMS.Std)
    (g : enc z.val = into n (enc x.val)) : rk w (point n) + rk w x ≤ rk w z := by
  letI := w
  induction x using w.wf.induction generalizing z with
  | h x ih =>
    rcases le_or_gt x.val (point n).val with e|e
    · exact embedding w n x z e g
    have pos : 0 < rk w x := bot_le.trans_lt ((Ordinal.typein_lt_typein BTBMS.Std.lt).mpr e)
    apply (Ordinal.add_le_iff pos.ne').mpr
    intro a ha
    obtain ⟨y,rfl⟩ := Ordinal.typein_surj BTBMS.Std.lt (ha.trans (Ordinal.typein_lt_type _ x))
    have l : y.val < x.val := (Ordinal.typein_lt_typein BTBMS.Std.lt).mp ha
    have u : Path (into n (enc y.val)) (enc z.val) := by
      rw [g];exact Relation.ReflTransGen.lift (into n) (fun v b t => into_step n v b t) _ _ (between w x y l)
    obtain ⟨v,h,t⟩ := path_of_std z.property u
    apply lt_of_le_of_lt (ih y l ⟨v,h⟩ t)
    apply (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr
    apply (lt_iff _ _).mp
    change ExprLt (enc v) _
    rw [t,g,into_lt];exact (lt_iff _ _).mpr l

theorem many (w : GlobalWO) (n m : ℕ) :
    ∃ x : BTBMS.Std, enc x.val = tiles n (m+1) ∧ rk w (point n) * ((m+1 : ℕ) : Ordinal) ≤ rk w x := by
  induction m with
  | zero =>
    refine ⟨point n,?_,by simp⟩
    rw [tiles,tiles,into,sh,raise,Expr.append_nil];exact enc_seed (n+1)
  | succ m ih =>
    obtain ⟨x,g,l⟩ := ih
    obtain ⟨y,s,e⟩ := (generated_iff _).mp (hit (control_std n) (control_children n (m+1)))
    refine ⟨⟨y,s⟩,e,?_⟩
    rw [tiles,←g] at e
    rw [show m+1+1=1+(m+1) by omega,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    exact (add_le_add_right l _).trans (lifted w n x ⟨y,s⟩ e)

theorem control_bound (w : GlobalWO) (n : ℕ) :
    ∃ z : BTBMS.Std, enc z.val = control n ∧ rk w (point n) * ω ≤ rk w z := by
  letI := w
  obtain ⟨z,s,e⟩ := (generated_iff _).mp (control_std n)
  refine ⟨⟨z,s⟩,e,?_⟩
  rw [←Ordinal.iSup_natCast,Ordinal.mul_iSup]
  apply Ordinal.iSup_le
  intro m
  obtain ⟨x,g,l⟩ := many w n m
  have u := R4Validity.fs_lt (control_std n) (by simp [control,mark]) (control_children n m)
  rw [←g,←e] at u
  have b : rk w x < rk w ⟨z,s⟩ := (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr ((lt_iff _ _).mp u)
  exact (mul_le_mul_right (Nat.cast_le.mpr (Nat.le_succ _)) _).trans (l.trans b.le)

theorem times_omega (w : GlobalWO) {a : Ordinal.{0}} (ha : a < B w) : a * ω < B w := by
  letI := w
  obtain ⟨x,rfl⟩ := Ordinal.typein_surj BTBMS.Std.lt ha
  obtain ⟨n,u⟩ := cover x.property
  have s : x.val < (point n).val := lt_of_le_of_lt u (seed_strict (Nat.lt_succ_self n))
  have l : rk w x < rk w (point n) := (Ordinal.typein_lt_typein BTBMS.Std.lt).mpr s
  obtain ⟨z,_,e⟩ := control_bound w n
  exact ((mul_le_mul_left l.le _).trans e).trans_lt (Ordinal.typein_lt_type _ z)

#print axioms times_omega
end R5Pos
