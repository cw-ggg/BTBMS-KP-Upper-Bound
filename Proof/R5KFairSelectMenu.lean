import R5KFairSelectRoot

/-! Simultaneous failure at one prescribed width, even for several original trees. -/
set_option autoImplicit false
noncomputable section
namespace R5KFairSelect
open R5KFairEscape R5KFairSimultaneous R5KFairAudit R5KFairCompile R5KLogic R5KLowerGap
open OneY.PairPTO.ACA.Second OmegaY.PTO.Gap R4Logic Function
open R5KLowerRestart.FairRun (X)
open R5KWorlds
open R5KLowerRestart.FairRun (graph)
open scoped Classical
abbrev Task (F : Set Formula) (Q : Declared.Order) := Tree F false true [goal Q] × Body
variable {F : Set Formula} {B : Body} {o : OrderD} {ρ : Valuation} {Q : Declared.Order}
  {w u v : World} {i L q m n : ℕ} {f g : X → X} {d : Tree F false true [goal Q]}
  {T : Finset (Task F Q)}

def Fits (m : ℕ) (t : Task F Q) := t.1.height+1 < m ∧ t.1.cuts < m

theorem batch (fit : ∀ t ∈ T, Fits m t) (budget : width Q m ≤ L)
    (room : bank L (fuel L m) ≤ q) (z : Core B o ρ Q i L w)
    (cash : Funds w q (n+T.card*m)) :
    ∃ v f, Pass o ρ w v q f ∧ Funds v q n ∧ ∀ u g, Pass o ρ v u q g →
      ∀ t ∈ T, Clash t.2 o ρ Q t.1 i L u := by
  induction T using Finset.induction_on generalizing n with
  | empty => exact ⟨_,_,same z.lose cash.pay,cash.lower (by omega),by simp⟩
  | @insert t T nt ih =>
    rw [Finset.card_insert_of_notMem nt,Nat.succ_mul,add_comm (T.card*m),← add_assoc] at cash
    obtain ⟨v,f,h,c,r⟩ := ih (fun j a => fit j (Finset.mem_insert_of_mem a)) cash
    have p := fit t (Finset.mem_insert_self ..)
    have a := z.move (asStep h (k := 0) (by unfold bank fuel at *; omega))
    obtain ⟨u,g,j,s,b⟩ := root t.1 p.1 p.2 budget room (switch t.2 a) c
    refine ⟨_,_,join h j,s,fun y k e t' l => ?_⟩
    rcases Finset.mem_insert.mp l with rfl|l
    · exact b y k e
    exact r _ _ (join j e) t' l

structure Blocked (o : OrderD) (ρ : Valuation) (Q : Declared.Order) (T : Finset (Task F Q))
    (i L m : ℕ) (w : World) : Prop where
  common : Common o ρ Q i m L w
  joint : ∀ d : Tree F false true [goal Q], d.height+1 < m → d.cuts < m → Joint o ρ Q d i L m w
  runs : ∀ t ∈ T, Clash t.2 o ρ Q t.1 i L w
  hit : ∀ t ∈ T, LocalGuard t.2 o ρ Q t.1 i L m w → ∃ s τ, OnSite t.2 o ρ Q t.1 i L w s τ

theorem block (fit : ∀ t ∈ T, Fits m t) (budget : width Q m ≤ L)
    (room : bank L (fuel L m) ≤ q) (z : Core B o ρ Q i L w) (pay : Pay w (q+1)) :
    ∃ v f, Pass o ρ w v q f ∧ ∀ u g, Pass o ρ v u q g → Blocked o ρ Q T i L m u := by
  obtain ⟨a,b,h,c⟩ := stock z.lose pay (0+T.card*m)
  have p : bank L 1 ≤ q := by unfold bank fuel at *; omega
  obtain ⟨v,f,r,_,k⟩ := batch fit budget room (z.move (asStep h p)) c
  refine ⟨v,_,join h r,fun u g j => ?_⟩
  have y := z.move (asStep (join (join h r) j) p)
  have t := j.paid.lower room
  exact ⟨⟨t,fun D => switch D y⟩,fun d ht cut => joint (fun D => rooted d ht cut budget (switch D y) t),
    k u g j,fun a l => (k u g j a l).hit (switch _ y) t budget⟩

theorem registered (h : Funds w q n) (price : 1 ≤ q) (j : i ∈ w.A) :
    H B o ρ w (.num true (.num i)) := by
  rw [Funds,List.replicate_succ] at h
  obtain ⟨x,a,b,e,_⟩ := h
  exact holds.mpr ⟨x,a.1,price.trans b,lower e price,fun _ _ u _ => u.nums j⟩

/-- Register the whole stack in the first original step. Only one entry is
spent for the numerical decision. The original seven charges remain. -/
theorem funded {p v : D} {k : ℕ} (n : ℕ) (len : 5 ≤ L) (l : p < v) (e : Edge (bank L (k+9)) p.val v.val)
    (hi : Inc o v < rank Q i) : ∃ w, Started o Q i L k (single i p v l) w ∧
      Funds w (bank L (k+8)) n := by
  letI := o
  have inc : StrictMono (Inc o) := fun _ _ t => (Ordinal.typein_lt_typein _).mpr t
  have r := rules emptyB o len
  let u := single i p v l
  have lose : Lose o (rank Q) u := by
    intro j m; rw [show u.A = {i} from rfl,Finset.mem_singleton] at m
    subst j; exact hi
  have pay : Pay u (bank L (k+9)) := ⟨_,Finset.mem_singleton_self _,e⟩
  let q := bank L (k+8)
  obtain ⟨t,f,a,b⟩ := load (q := q) lose pay (n+1)
  have h : H emptyB o (rank Q) t (.num true (.num i)) :=
    registered b (by unfold q bank; omega) (a.nums (Finset.mem_singleton_self _))
  obtain ⟨w,g,j,c,neg|neg⟩ := takeTag (B := emptyB) (t := .num false (NumF.noneLeast Q))
    a.lose b (by change 12+1 < q; unfold q bank; omega)
  · have d : Step o (rank Q) t w L (k+7) g := asStep j le_rfl
    obtain ⟨_,b₁,j,n⟩ := r.splitAll d.lose d.paid neg le_rfl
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
  have pos : H emptyB o (rank Q) w (.num true (NumF.noneLeast Q)) := not_not.mp neg
  have d : Step o (rank Q) t w L (k+7) g := asStep j le_rfl
  have z : Core emptyB o (rank Q) Q i L w :=
    ⟨d.lose,len,h.carry d.toKeep (cheap (Nat.zero_le _) _),pos⟩
  exact ⟨w,⟨lose,pay,t,f,g,a,d,fun B => ⟨(independent ..).mp h,switch B z⟩⟩,c⟩

theorem started (fit : ∀ t ∈ T, Fits m t) (budget : width Q m ≤ L)
    (start : Started o Q i L (fuel L m) u w) (cash : Funds w (reserve L m) (0+T.card*m)) :
    ∃ v, Started o Q i L (fuel L m) u v ∧ Blocked o (rank Q) Q T i L m v := by
  obtain ⟨l,p,a,f,g,h,k,z⟩ := start
  obtain ⟨v,b,j,_,r⟩ := batch fit budget (by unfold reserve bank; omega) (z emptyB).2 cash
  have all := r _ _ (same j.lose j.paid)
  have core (B : Body) := (z B).2.move (asStep j (k := 0) (by unfold reserve bank fuel; omega))
  have fee : Pay v (bank L (fuel L m)) := j.paid.lower (by unfold reserve bank; omega)
  refine ⟨v,⟨l,p,a,f,b ∘ g,h,?_,fun B => ⟨(z B).1,core B⟩⟩,⟨fee,core⟩,
    fun d ht cut => joint (fun B => rooted d ht cut budget (core B) fee),
    all,fun t mem => (all t mem).hit (core _) fee budget⟩
  exact ⟨chain k.toKeep j.toKeep le_rfl,j.lose,j.paid.lower (by unfold reserve bank; omega)⟩

theorem edge (fit : ∀ t ∈ T, Fits m t) (budget : width Q m ≤ L)
    {p v : D} (l : p < v) (e : Edge (bank L (fuel L m + 9)) p.val v.val) :
    Inc o v < rank Q i ↔ ∃ w, Started o Q i L (fuel L m) (single i p v l) w ∧
      Blocked o (rank Q) Q T i L m w := by
  constructor
  · intro h
    obtain ⟨_,j,c⟩ := funded (0+T.card*m) (by unfold width at budget; omega) l e h
    exact started fit budget j c
  rintro ⟨w,j,_⟩
  exact j.1 i (Finset.mem_singleton_self _)

end R5KFairSelect
