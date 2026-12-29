import R5KFairCheckpointSlice
set_option autoImplicit false
noncomputable section
namespace R5KFairCheckpoint
open R5KLowerGap R5KFairLevels R5KWorlds R5KLogic Ordinal
open R5KLowerRestart.FairRun (graph)
open R5KFairCompile (OrderD Inc bank)
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin R4Logic GapStudy.Separation
variable {o : OrderD} {n i : ℕ} {P Q : Declared.Order} {α β : O}

theorem floor (h : Force (J n) α) (a : Charge o n Q i) : α ≤ rank Q i := by
  obtain ⟨B,ρ,w,c,x,m,e⟩ := a
  let v := { w with L := insert (J n) w.L }
  have keep : Keep w v 14 id :=
    ⟨⟨fun r => r.1,fun _ _ l => l,fun _ => le_rfl,Finset.Subset.refl _,Finset.subset_insert ..,
      fun _ _ _ u => u⟩,fun _ _ _ u => u⟩
  have bad : Bad B o ρ Q i [J n] :=
    ⟨v,⟨c.lose,c.len,H.carry c.num keep (show 1 < 14 by decide),H.carry c.bad keep
      (show 11 < 14 by decide)⟩,x,whole (w:=v) m,Finset.mem_insert_self ..,e,trivial⟩
  have low : Earn B o ρ Q [] 0 := fun _ _ => bot_le
  simpa using h.add low i bad

/-- One numerical test on an actual K source, with finite registration of keys. -/
def CheckPoint (o : OrderD) (n : ℕ) (α : O) := ∃ (P : Declared.Order) (i : ℕ),
    Bare.proves Schema.KNamed P ∧ α ≤ rank P i ∧ ¬Charge o n P i

theorem CheckPoint.gain (t : CheckPoint o n α) : Force (J (max n 14 + 2)) (Order.succ α) := by
  obtain ⟨P,i,_,l,no⟩ := t
  exact forcePoint (le_max_right ..) (fun a => no (a.lower (le_max_left ..))) l

theorem CheckPoint.boost (t : CheckPoint o n α) (h : β < Order.succ α * upper) :
    ∃ b γ, Force (J b) γ ∧ β < γ := by
  have pos : 0 < Order.succ α := bot_le.trans_lt (Order.lt_succ _)
  obtain ⟨x,l,e⟩ := ((isNormal_mul_right pos).lt_iff_exists_lt succLimit).mp h
  obtain ⟨m,k⟩ := cofinalStage l
  exact ⟨_,_,scale t.gain pos m,e.trans ((isNormal_mul_right pos).strictMono k)⟩

theorem CheckPoint.amplify (t : CheckPoint o n α) (h : Q.full.otp < Order.succ α * upper) :
    graph.Script o Q := by
  obtain ⟨_,_,r,l⟩ := t.boost h
  exact scriptAt r l.le o

theorem available (o : OrderD) (l : α < upper) : ∃ n, CheckPoint o n α := by
  obtain ⟨P,e,pr⟩ := sourceOfType le_rfl
  letI := P.full.wo
  obtain ⟨i,r⟩ := typein_surj P.full.lt ((l.trans_eq e.symm).trans_le P.bound)
  obtain ⟨n,t⟩ := cofinalStage l
  exact ⟨_,P,i,pr,r.ge,fun a => t.not_ge ((floor (forceStage n) a).trans_eq r)⟩

theorem launch (h : Graph.pos o graph.a ≤ rank Q i) (n : ℕ) : Charge o n Q i := by
  letI := o
  have inc : StrictMono (Inc o) := fun _ _ t => (typein_lt_typein _).mpr t
  obtain ⟨p,v,l,m,e⟩ := graph.pair (bank 5 (n+9))
  let B : Body := fun _ _ _ _ => False
  have r := rules B o (show 5 ≤ 5 from le_rfl)
  obtain ⟨w,eq,a,pay⟩ := start B o 5 (n+9) p v l e i
  have loss : (game B o 5).losing (Inc o) (rank Q) w := by
    intro j u
    rw [a,Finset.mem_singleton] at u
    rw [eq,u]; exact (inc m).trans_le h
  obtain ⟨_,d,u⟩ := r.accept loss pay (show i ∈ _ from by simp [a])
  obtain ⟨w',g,neg|pos⟩ := r.decide (a := NumF.noneLeast Q) d.lose d.paid le_rfl
  · obtain ⟨_,b₁,j,n⟩ := r.splitAll g.lose g.paid neg le_rfl
    obtain ⟨_,b₂,m,s⟩ := r.splitImp b₁.lose b₁.paid n (by decide : 4 ≤ 5)
    obtain ⟨_,b₃,z,_⟩ := r.splitImp b₂.lose b₂.paid s (by decide : 3 ≤ 5)
    have jm := r.member b₃.lose (b₃.keep m (Nat.zero_le _))
    obtain ⟨y,lt,eq⟩ := predecessor Q (b₃.lose j jm)
    obtain ⟨_,b₄,strict⟩ := r.drop b₃.lose b₃.paid
    obtain ⟨_,q,member⟩ := r.insert b₄.lose b₄.paid y ((inc strict).trans_eq eq.symm)
    have kept := q.keep (b₄.keep z (by decide : 2 ≤ 5)) (by decide : 2 ≤ 5)
    obtain ⟨_,b₅,a₅⟩ := r.useAll q.lose q.paid kept y le_rfl (by decide)
    obtain ⟨_,b₆,a₆⟩ := r.accept b₅.lose b₅.paid (b₅.nums member)
    obtain ⟨_,b₇,a₇⟩ := r.useImp b₆.lose b₆.paid (b₆.keep a₅ (by decide : 1 ≤ 5)) a₆
      (by decide : 1 ≤ 5)
    exact (r.truth b₇.lose a₇ lt).elim
  exact ⟨B,rank Q,w',⟨g.lose,le_rfl,g.keep u (Nat.zero_le _),pos⟩,
    Pay.lower (q:=bank 5 (n+7)) g.paid (by unfold bank; omega)⟩

#print axioms CheckPoint.amplify
#print axioms available
end R5KFairCheckpoint
