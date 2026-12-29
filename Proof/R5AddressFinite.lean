import R5AddressTotal

/-! 逐次给出普通 BTBMS 全序型之后各个有限后继的原版最短地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Address
open IBLP IBLP.WF030 IBLP.Shift
open R5TriDepth (Q total longest limit_word maximal reached common_test base_lt absolute)
variable {X Z : Diagram} {i : Ordinal.{0}} {w : List ℕ}

def iterate (Z : Diagram) (w : List ℕ) (n : ℕ) :=
  Nat.rec (motive := fun _ => List ℕ) w (fun _ u => upgrade Z u) n

def extend (X : Diagram) (n : ℕ) :=
  Nat.rec (motive := fun _ => Diagram) X (fun _ Y => raise Y) n

theorem below_succ (s : Sound Z) (p : 0 < (active Z).pivot) (e : i < R Z) : i + 1 < R Z := by
  have a := e
  rw [expand_lim s p,Ordinal.lt_iSup_iff] at a
  obtain ⟨j,b⟩ := a
  rw [← Order.succ_eq_add_one]
  exact (Order.succ_le_of_lt b).trans_lt (step_lt s ⟨by
    intro h;rw [h,rank_empty] at e;exact (not_lt_of_ge bot_le) e,j+2,rfl⟩)

theorem iteration (p : Path D Z) (l : 0 < (active Z).pivot) (c : Star.certificate X Z w = true)
    (a : R X < R Z) (n : ℕ) :
    R (extend X n) = R X + n ∧ R (extend X n) < R Z ∧
    Star.certificate (extend X n) Z (iterate Z w n) = true ∧
    run op Z (iterate Z w n) = extend X n ∧
    ∀ v, run op Z v = extend X n → (iterate Z w n).length ≤ v.length := by
  induction n with
  | zero =>
    exact ⟨by simp [extend],a,c,Star.shortest p c⟩
  | succ n ih =>
    obtain ⟨e,b,f,g,_⟩ := ih
    have ne : iterate Z w n ≠ [] := by
      intro h;rw [h] at g
      exact b.ne (congrArg R (show Z = extend X n from g).symm)
    obtain ⟨_,_,r,t,_⟩ := upgrade_spec p f ne rfl
    refine ⟨?_,r.trans_lt (below_succ (sound030.ofPath p) l b),t,Star.shortest p t⟩
    change R (raise (extend X n)) = _
    rw [r,e,Nat.cast_add_one,add_assoc]

theorem series : ∃! w, longest D w ∧
    ∀ n : ℕ, let X := extend (run op D w) n
             let v := iterate D w n
             R X = total + n ∧ R X < R Q ∧
             fromLimit 0 (address v) = X ∧ Star.certificate X D v = true ∧
             ∀ j u, fromLimit j u = X → 3+v.length ≤ 1+u.length := by
  have p : Path D D := .here _
  have l := R5NewLocated.below_D
  obtain ⟨w,h,u⟩ := limit_word p l.le
  have d := (maximal p l.le).mp h
  have e := ((reached p l.le).mp d).2
  have b (n : ℕ) : total + n < R Q := by
    induction n with
    | zero => simpa using (show total < R Q from R5NewClock.ordinary_strict)
    | succ n ih =>
      rw [Nat.cast_add_one,← add_assoc]
      exact below_succ (sound030.ofPath (TR.seed_path 0)) (by rw [show Q = OrdinalBridge.cut 0 from OrdinalBridge.endpoints.2.2.symm];decide) ih
  refine ⟨w,⟨h,?_⟩,fun v f => u v f.1⟩
  intro n
  obtain ⟨a,z,c,_⟩ := iteration p (by decide) (common_test p l.le d.1) (e.trans_lt l) n
  rw [e] at a
  have j := absolute c (base_lt.trans_le (le_self_add.trans_eq a.symm)) z
  exact ⟨a,a.trans_lt (b n),j.1,c,j.2⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 9000000 in
/-- 可直接运行的 0302 后继示例。 -/
theorem example_Q : upgrade D [2] = [3,0,0] ++ List.replicate 16 1 := by cbv

end R5Address
