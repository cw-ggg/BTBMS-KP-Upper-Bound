import R5KVarySeedScale
set_option autoImplicit false
noncomputable section
namespace R5KVarySeed
open R5KLowerRestart R5KLowerRestart.FairRun R5KLowerGap BTBMS Ordinal
open R5KFairCompile (D OrderD Inc)
open R5KFairLevels (O)
open R5KFairOverflow.Deep (theta first fix mono)

noncomputable def epsOmega : O := ⨆ n : ℕ, theta (n+1)

variable {o : OrderD} {i n : ℕ} {x z : D} {y : X} {α β : O}

theorem below (n : ℕ) : theta (n+1) < epsOmega :=
  Ordinal.lt_iSup_iff.mpr ⟨n+1,mono (Nat.lt_succ_self _)⟩

theorem large : 1 < epsOmega := (show theta 0 < theta 1 from mono (by decide)).trans (below 0)

theorem limit : Order.IsSuccLimit epsOmega := by
  refine Ordinal.isSuccLimit_iff.mpr ⟨(one_pos.trans large).ne',Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  intro x l
  obtain ⟨n,h⟩ := Ordinal.lt_iSup_iff.mp l
  exact (Order.succ_le_iff.mpr h).trans_lt (below n)

theorem fixed : omega0 ^ epsOmega = epsOmega := by
  have h := isNormal_opow one_lt_omega0
  apply le_antisymm _ (h.strictMono.id_le _)
  apply le_of_not_gt
  intro l
  obtain ⟨x,a,b⟩ := (h.lt_iff_exists_lt limit).mp l
  obtain ⟨n,k⟩ := Ordinal.lt_iSup_iff.mp a
  exact (b.trans (h.strictMono k)).not_ge ((fix n).trans_le (below n).le)

def Gain (o : OrderD) (n : ℕ) (α : O) := ∀ i, Credit o i (J n) α

theorem Gain.step (h : Gain o n α) (p : 0 < α) : Gain o (n+1) (α * epsOmega) := by
  intro i
  constructor
  intro f x y q early sq le e z zx
  have pay : graph.edge (J (n+1)) x.val y := by
    change route.Edge x.val y (fun _ => J (n+1))
    rw [← cost_J f]
    rcases le.eq_or_lt with rfl|lt
    · exact e
    exact Route.Edge.lower fair e (early.legal ((Certificate.rung _).mono (Nat.zero_le _))
      (prices.monotone (Nat.zero_le _))) (early.cheap ((closed_J _).mono (Nat.zero_le _)) sq lt)
  apply le_of_not_gt
  intro low
  have norm := (isNormal_add_right (Inc o z)).comp (isNormal_mul_right p)
  obtain ⟨a,l,b⟩ := (norm.lt_iff_exists_lt limit).mp low
  obtain ⟨j,u⟩ := Ordinal.lt_iSup_iff.mp l
  obtain ⟨g,base⟩ := supply pay j
  have c := scaleLine (h j) p (k:=2) (j:=j+1) (by omega) 1
  rw [first,fix] at c
  apply (b.trans (norm.strictMono u)).not_ge
  apply c.bound (x:=x) (y:=y) base ((closed_J _).mono (Nat.zero_le _)) le_rfl _ z zx
  rw [cost_J]; exact pay

theorem iter (o : OrderD) (n : ℕ) : Gain o n (epsOmega ^ (n : O)) := by
  induction n with
  | zero => rw [Nat.cast_zero,opow_zero]; exact fun i => unit o i _
  | succ n ih => rw [R5KFairCompile.castNext,opow_succ]; exact ih.step (opow_pos _ (one_pos.trans large))

theorem interval (o : OrderD) (e : graph.edge (J n) x.val y) (l : z < x) :
    Inc o z + epsOmega ^ (n : O) ≤ Inc o x := by
  let f : ℕ → X := fun _ => x.val
  have a : Early 0 f x.val := ⟨fun _ _ _ m => by omega,fun _ m => by omega⟩
  apply (iter o n 0).bound (x:=x) (y:=y) a (closed_J _) le_rfl _ z l
  rw [cost_J]; exact e

theorem single (o : OrderD) (e : graph.edge (J 1) x.val y) (l : z < x) :
    Inc o z + epsOmega ≤ Inc o x := by simpa only [Nat.cast_one,opow_one] using interval o e l

noncomputable def cap : O := epsOmega ^ omega0

theorem common (o : OrderD) (z : D) (l : z < graph.a) : Inc o z + cap ≤ Inc o graph.a := by
  apply le_of_not_gt
  intro low
  have norm := (isNormal_add_right (Inc o z)).comp (isNormal_opow large)
  obtain ⟨a,k,b⟩ := (norm.lt_iff_exists_lt isSuccLimit_omega0).mp low
  obtain ⟨n,rfl⟩ := lt_omega0.mp k
  exact b.not_ge (interval (n:=n) (y:=FairRun.b) o
    (Route.weaken (P:=route) (q:=top) graph.initial (Price.rung_fits n 0)
      (between n).1 (between n).2.le) l)

theorem localBound (ac : Acc BTBMS.Std.lt tip) : cap < rho ac := by
  letI := order ac
  obtain ⟨_,v,_,l,_⟩ := graph.pair 0
  have bound := common (order ac) v l
  exact (le_add_self.trans bound).trans_lt ((typein_lt_type _ graph.a).trans_le (fits ac))

theorem ordinary (o : IsWellOrder BTBMS.Std BTBMS.Std.lt) :
    letI := o
    cap < typein BTBMS.Std.lt tip ∧ typein BTBMS.Std.lt tip < typein BTBMS.Std.lt fourth ∧
    typein BTBMS.Std.lt fourth < type BTBMS.Std.lt := by
  letI := o
  exact ⟨(localBound (o.wf.apply tip)).trans_eq (rank_eq o),
    (typein_lt_typein _).mpr star_lt,typein_lt_type _ fourth⟩

#print axioms fixed
#print axioms single
#print axioms common
#print axioms ordinary
end R5KVarySeed
