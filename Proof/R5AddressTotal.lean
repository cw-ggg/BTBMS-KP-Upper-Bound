import R5AddressRun
import R5NewLocated
import R5NewClockComplete

/-! 普通 BTBMS 全序型的地址与其严格后继的地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Address
open IBLP IBLP.WF030 IBLP.Shift
variable {X Z : Diagram} {i : Ordinal.{0}} {w : List ℕ}

theorem upgrade_spec (p : Path D Z) (c : Star.certificate X Z w = true)
    (ne : w ≠ []) (e : R X = i) :
    let v := upgrade Z w
    trace i Z v ∧ run op Z v = raise X ∧ R (raise X) = i + 1 ∧
    Star.certificate (raise X) Z v = true ∧
    ∀ a, R (run op Z a) = i + 1 → v.length ≤ a.length := by
  rcases List.eq_nil_or_concat w with rfl|⟨u,k,b⟩
  · contradiction
  rw [List.concat_eq_append] at b
  subst w
  have s := sound030.ofPath p
  have h : ¬gone i Z := (live s).mpr (e.symm.trans_lt (above p c))
  obtain ⟨v,t,_⟩ := finite s h
  have eq := computes p c e t
  have q := below_run p (u++[k])
  rw [(Star.shortest p c).1] at q
  have r := final_row p h t q e
  have test := strict_test p h t
  rw [r] at test
  dsimp only
  rw [eq]
  exact ⟨t,r,by rw [← r,(finish s h t).1,Order.succ_eq_add_one],test,
    fun a f => strict_shortest p h t (f.trans (Order.succ_eq_add_one _).symm)⟩

open R5TriDepth (Q total below crosses longest limit_word maximal reached common_test base_lt absolute)

theorem limit (p : Path D X) (e : R X = total) : 0 < (active X).pivot := by
  have ne : X ≠ [] := fun f => (below 0).not_ge (by rw [← e,f,rank_empty];exact bot_le)
  by_contra! h
  have a := succ_eq (sound030.ofPath p) ne (Nat.eq_zero_of_le_zero h)
  obtain ⟨n,b⟩ := crosses ((Order.lt_succ _).trans_eq (a.symm.trans e))
  exact b.not_ge (Order.lt_succ_iff.mp ((below n).trans_eq (e.symm.trans a)))

def address (w : List ℕ) := [3,0] ++ w

theorem shortest (c : Star.certificate X D w = true) (e : R X = total) :
    let v := upgrade D w
    0 < (active X).pivot ∧ R (raise X) = total+1 ∧
    fromLimit 0 (address w) = X ∧ fromLimit 0 (address v) = raise X ∧
    (∀ j u, fromLimit j u = X → 3+w.length ≤ 1+u.length) ∧
    (∀ j u, fromLimit j u = raise X → 3+v.length ≤ 1+u.length) := by
  have p : Path D X := sound030.paths.mp ⟨w,(Star.shortest (.here _) c).1⟩
  have a := e.trans_lt R5NewLocated.below_D
  have b := base_lt.trans_eq e.symm
  have ne : w ≠ [] := by
    rintro rfl
    exact a.ne (congrArg R (show D = X from (Star.shortest (.here _) c).1).symm)
  obtain ⟨_,_,z,f,_⟩ := upgrade_spec (.here _) c ne e
  have r : R (raise X) < R D := by
    rw [z,← Order.succ_eq_add_one]
    exact (Order.succ_le_of_lt (show total < R Q from R5NewClock.ordinary_strict)).trans_lt
      (step_lt sound030 ⟨by decide,2,rfl⟩)
  have u := absolute c b a
  have l := absolute f (base_lt.trans ((Order.lt_succ _).trans_eq
    ((Order.succ_eq_add_one _).trans z.symm))) r
  exact ⟨limit p e,z,u.1,l.1,u.2,l.2⟩

theorem actual : ∃! w, longest D w ∧
    let X := run op D w
    let v := upgrade D w
    R X = total ∧ 0 < (active X).pivot ∧ R (raise X) = total+1 ∧
    fromLimit 0 (address w) = X ∧ fromLimit 0 (address v) = raise X ∧
    (∀ j u, fromLimit j u = X → 3+w.length ≤ 1+u.length) ∧
    (∀ j u, fromLimit j u = raise X → 3+v.length ≤ 1+u.length) := by
  have p : Path D D := .here _
  have l := R5NewLocated.below_D.le
  obtain ⟨w,h,u⟩ := limit_word p l
  have d := (maximal p l).mp h
  have e := ((reached p l).mp d).2
  exact ⟨w,⟨h,e,shortest (common_test p l d.1) e⟩,fun v f => u v f.1⟩

end R5Address
