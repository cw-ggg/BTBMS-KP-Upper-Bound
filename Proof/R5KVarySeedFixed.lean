import R5KVarySeedReset
set_option autoImplicit false
noncomputable section
namespace R5KVarySeed.Fixed
open R5KLowerRestart R5KLowerRestart.Inner R5KLowerRestart.FairRun R5KLowerGap Ordinal
open R5KFairCompile (D OrderD Inc)
open R5KFairLevels (O)
open Game (Force)
open Strip (zeta omegaZeta zetaFixed limitE height resetPath finiteCof opow_height)
open OmegaY.PTO.Gap
variable {b n : ℕ} {x z : D} {y : X} {α β : O} {Q : Declared.Order}

theorem large : 1 < zeta := one_lt_omega0.trans omegaZeta

theorem lim : Order.IsSuccLimit zeta := zetaFixed ▸ limitE zeta

theorem fixed : omega0 ^ zeta = zeta := by
  exact (congrArg (fun x : O => omega0 ^ x) zetaFixed.symm).trans ((Strip.fixedE zeta).trans zetaFixed)

theorem cof (l : β < zeta) : ∃ n j : ℕ, β < height n j := by
  obtain ⟨n,h⟩ := Strip.cofinal l
  obtain ⟨j,u⟩ := finiteCof h
  exact ⟨n,j,u⟩

theorem scale (h : Force (J b) α) (p : 0 < α) : Force (J (b+1)) (α * zeta) := by
  have leg : Game.Valid (J (b+1)) := ⟨⟨0,.rung _⟩,h.floor.trans (prices (Nat.lt_succ_self b)).le⟩
  refine ⟨leg,?_⟩
  intro B o ρ Q s d earn u bad
  apply le_of_not_gt
  intro low
  have norm := (isNormal_add_right d).comp (isNormal_mul_right p)
  obtain ⟨a,l,r⟩ := (norm.lt_iff_exists_lt lim).mp low
  obtain ⟨n,j,w⟩ := cof l
  obtain ⟨F,W,g,m,hist,lt⟩ := resetPath b n j
  rw [← ladder_key (2*(n+1)+j)] at h
  have gain := Game.real g (by simp [ladder]) (Nat.succ_pos _) m hist h p
  rw [opow_height] at gain
  exact (r.trans (norm.strictMono w)).not_ge ((Game.transport gain leg lt.le).add earn u bad)

theorem force16 : Force (J 16) zeta := by simpa only [one_mul] using scale Game.one one_pos

theorem stages (n : ℕ) : Force (J (15+n)) (zeta ^ (n : O)) := by
  induction n with
  | zero => simpa using Game.one
  | succ n ih =>
    rw [R5KFairCompile.castNext,opow_succ]
    exact scale ih (opow_pos _ (one_pos.trans large))

theorem step {o : OrderD} (h : Gain o n α) (p : 0 < α) : Gain o (n+1) (α * zeta) := by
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
  obtain ⟨a,l,b⟩ := (norm.lt_iff_exists_lt lim).mp low
  obtain ⟨m,j,u⟩ := cof l
  obtain ⟨g,base⟩ := supply pay (2*(m+1)+j)
  obtain ⟨F,W,d,fit,hist,lt⟩ := resetPath n m j
  have anchor := h (2*(m+1)+j)
  rw [← ladder_key (2*(m+1)+j)] at anchor
  have cg := d.real (by simp [ladder]) (Nat.succ_pos _) fit hist
    (by rw [ladder_key]; exact prices.monotone (Nat.zero_le _)) anchor p
  rw [opow_height] at cg
  apply (b.trans (norm.strictMono u)).not_ge
  apply cg.bound (x:=x) (y:=y) base ((closed_J _).mono (Nat.zero_le _)) lt.le _ z zx
  rw [cost_J]; exact pay

theorem iter (o : OrderD) (n : ℕ) : Gain o n (zeta ^ (n : O)) := by
  induction n with
  | zero => rw [Nat.cast_zero,opow_zero]; exact fun i => unit o i _
  | succ n ih => rw [R5KFairCompile.castNext,opow_succ]; exact step ih (opow_pos _ (one_pos.trans large))

theorem interval (o : OrderD) (e : graph.edge (J n) x.val y) (l : z < x) :
    Inc o z + zeta ^ (n : O) ≤ Inc o x := by
  let f : ℕ → X := fun _ => x.val
  have a : Early 0 f x.val := ⟨fun _ _ _ m => by omega,fun _ m => by omega⟩
  apply (iter o n 0).bound (x:=x) (y:=y) a (closed_J _) le_rfl _ z l
  rw [cost_J]; exact e

theorem single (o : OrderD) (e : graph.edge (J 1) x.val y) (l : z < x) :
    Inc o z + zeta ≤ Inc o x := by simpa only [Nat.cast_one,opow_one] using interval o e l

noncomputable def cap : O := zeta ^ omega0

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

theorem cofinal (l : β < cap) : ∃ n : ℕ, β < zeta ^ (n : O) := by
  obtain ⟨a,m,b⟩ := ((isNormal_opow large).lt_iff_exists_lt isSuccLimit_omega0).mp l
  obtain ⟨n,rfl⟩ := lt_omega0.mp m
  exact ⟨n,b⟩

theorem script {Q : Declared.Order} (o : OrderD) (l : Q.otp < cap) : graph.Script o Q := by
  obtain ⟨n,u⟩ := cofinal l
  have k := (isNormal_opow large).strictMono (Nat.cast_lt.mpr (Nat.lt_succ_self n))
  have h : omega0 + zeta ^ (n : O) ≤ zeta ^ ((n+1 : ℕ) : O) := by
    have t := (isNormal_opow large).strictMono.monotone
      (show (1 : O) ≤ ((n+1 : ℕ) : O) by exact_mod_cast Nat.succ_pos n)
    rw [opow_one] at t
    have b : zeta ^ ((n+1 : ℕ) : O) = omega0 ^ (zeta * ((n+1 : ℕ) : O)) := by
      rw [opow_mul,fixed]
    exact (isPrincipal_add_omega0_opow _ ((omegaZeta.trans_le t).trans_eq b)
      (k.trans_eq b)).le.trans_eq b.symm
  exact Game.scriptAt (stages (n+1)) ((R5KFairLevels.padding Q).trans
    ((add_le_add_right u.le omega0).trans h)) o

theorem forceTop : Force top cap := by
  refine ⟨⟨⟨0,.initial⟩,(between 14).2.le⟩,?_⟩
  intro B o ρ Q s d earn u bad
  apply le_of_not_gt
  intro low
  have norm := (isNormal_add_right d).comp (isNormal_opow large)
  obtain ⟨a,l,r⟩ := (norm.lt_iff_exists_lt isSuccLimit_omega0).mp low
  obtain ⟨n,rfl⟩ := lt_omega0.mp l
  have q := stages n
  exact r.not_ge (q.add earn u (Game.reset bad q.toValid (between _).2 1))

theorem script16 (o : OrderD) (l : Q.otp ≤ zeta) : graph.Script o Q := by
  have principal := isPrincipal_add_omega0_opow zeta
  rw [fixed] at principal
  exact Game.scriptAt force16 (((R5KFairLevels.padding Q).trans
    (add_le_add_right l omega0)).trans_eq (principal.add_eq_right omegaZeta)) o

#print axioms forceTop
#print axioms script16
#print axioms force16
#print axioms single
#print axioms ordinary
#print axioms script
end R5KVarySeed.Fixed
