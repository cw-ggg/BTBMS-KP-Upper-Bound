import R5KWideSeedFrozen

/-! 无穷多个真实间隔，可以在每一个中独立重新开始运行。 -/
set_option autoImplicit false
namespace R5KWideSeed.Frozen
open BTBMS QB QB.History QB.History.Phys R5KLowerRestart Price
open R5KLowerPrice.Bridge (supply stackCol ready emit start first_lower)
open R5KLowerGap (fourth)

def cap (d : ℕ) := forest line (d+1)

theorem cap_eq (d : ℕ) : cap d = Tree.node (supply d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have e : tapeCols line (d+1) = supply d := Tree.node.inj ih
    have k : decode (d+1) Price.top.key = R5KLowerGap.price (d+1) 6 := by
      change decode _ (relKey 1 (R5KLowerGap.price 1 6)) = _
      rw [fixedPrice,← fixedPrice (d+1),printing]
    rw [cap,forest_succ,e]
    simp [supply,List.range_succ,stackCol,line,printLine,k]

theorem ready_std : IsStd ready := first_lower.reach.std (follow_std (.seed 4) start)

theorem cap_step (d : ℕ) : expand ready d = some (cap d) := by rw [cap_eq,emit]

theorem cap_std (d : ℕ) : IsStd (cap d) := .expand d ready_std (cap_step d)

theorem longer (T : Tape) (i : ℕ) : forest T i < forest T (i+1) := by
  rw [forest_succ]
  change Tree.cmpCols compare (tapeCols T i) (tapeCols T i ++ [_]) = .lt
  generalize tapeCols T i = L
  induction L with
  | nil => rfl
  | cons a t ih => rw [List.cons_append,Tree.cmpCols,Tree.cmpCol_self,Ordering.eq_then,ih]

theorem inc (T : Tape) : StrictMono (forest T) := strictMono_nat_of_lt_succ (longer T)

theorem caps : StrictMono cap := fun _ _ h => inc _ (Nat.succ_lt_succ h)

variable {d s : ℕ} {P : Route} {a : P.Name} {E : Forest}

theorem bottom (v : active d P s a E) : cap d < E := by
  obtain ⟨ha,T,z,t,j,b,rfl,_,g,m⟩ := v
  have u := (g.early (P.pos a s) (Route.width ha)).trans m.lt
  have l := b.1.trans (z.monotone (Nat.zero_le (P.pos a s)))
  rw [cap,forest,← b.2.cols]
  exact inc T (Nat.succ_lt_succ (l.trans_lt u))

theorem real (v : active d P s a E) : P.physical.active s a E := by
  obtain ⟨h,T,z,t,j,_,r⟩ := v
  exact ⟨h,T,z,t,j,r⟩

def offset (d : ℕ) : Site := OrderEmbedding.ofStrictMono (fun n => d+n)
  (fun _ _ h => Nat.add_lt_add_left h _)

theorem launch (d : ℕ) (P : Route) : active d P 0 P.last (cap (d+3)) := by
  have good : Good line (d+3+1) := by
    rintro (_|i) _
    · exact ⟨.inl rfl,by simp [line],.nil⟩
    exact ⟨.inr ⟨_,[],rfl⟩,by simp [line,top_fits],by simp [line]⟩
  have edge (i : ℕ) : Link line Price.top (i+1) i :=
    .one List.mem_cons_self (Nat.lt_succ_self _) le_rfl
  have one := (edge d).weaken mark_top.le
  have two := (edge (d+1)).weaken mark_top.le
  have both (i) (u : i < (P.graph 0).width) : Link line mark (d+2) (offset d i) := by
    rw [P.start.width] at u
    rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
    · exact two.trans one
    exact two
  refine ⟨le_rfl,line,offset d,d+2,d+3,⟨le_rfl,fun _ _ => rfl⟩,rfl,good,?_,
    (edge (d+2)).weaken mark_top.le⟩
  refine ⟨fun i u => (both _ u).lt,?_,?_,fun i u => (both i u).weaken help_mark.le,
    fun i u _ => both i u⟩
  · intro i j p hp
    obtain ⟨u,b,_⟩ := (P.graph 0).valid hp
    rw [P.start.width] at b
    rw [show i = 0 by omega,show j = 1 by omega]
    have l := (tag_lt (offset d)).monotone (P.start.first hp)
    rw [tag_top] at l
    exact (edge d).weaken l
  intro i j u b
  rw [P.start.width] at b
  rw [show i = 0 by omega,show j = 1 by omega]
  exact one

#print axioms bottom
#print axioms launch
end R5KWideSeed.Frozen
