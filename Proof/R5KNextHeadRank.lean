import R5KNextHeadForce
set_option autoImplicit false
noncomputable section
namespace R5KNextHead
open R5KLowerRestart R5KLowerRestart.Inner R5KLowerRestart.FairRun R5KLowerGap Ordinal
open R5KFairOverflow.Deep (lineGrowth)
open R5KFairCheckpoint (Pattern Rise)
open R5KFairLevels (O Force Valid)
open R5KFairCompile (D OrderD)
open R5KLowerPrice.Bridge (ladder ladder_key ladder_history)
variable {x : D} {y : X} {p q : BTBMS.Key} {α β : O}

theorem smaller (e : graph.edge q x.val y) (v : Valid p) (l : p ≤ q) : graph.edge p x.val y :=
  Route.weaken (r:=⟨p,0,v.legal⟩) e v.legal ((between 14).1.trans_le v.floor) l

theorem reflect (e : graph.edge q x.val y) (v : Valid p) (l : p < q) :
    ∃ z : D, z < x ∧ graph.edge p z.val x.val := by
  have xy : x.val < y := by
    obtain ⟨_,_,_,_,u,h,g,_⟩ := e
    rw [h,g]
    exact route.node_strict u.bounds.1 u.bounds.2
  obtain ⟨f,d⟩ := Route.batch (β:=fun _ => q) fair e [x.val] (by simpa) [] (by simp)
    [(x.val,fun _ => p)] (by
      intro w hw
      obtain rfl := List.mem_singleton.mp hw
      exact ⟨smaller e v l.le,0,fun _ _ => l⟩)
  have a := d.below x.val List.mem_cons_self
  exact ⟨⟨_,a.trans x.property⟩,a,d.terminal _ List.mem_cons_self⟩

/-- Direct reading from true closed-key edges. No source program is required. -/
theorem readRise {k t : ℕ} {P : Pattern k} {U W : Word} (o : OrderD)
    (u : Force (Inner.print 0 U) β) (len : U.length = t+1) (pos : 0 < t)
    (r : Rise k P α) (f : P.fits t W) (g : History 0 (U ++ W))
    (e : graph.edge (Inner.print 0 (U ++ W)) x.val y) : α ≤ Graph.pos o x := by
  induction r generalizing W x y with
  | zero => exact bot_le
  | via s _ ih =>
    obtain ⟨V,v,h,l⟩ := s len pos f g
    exact ih v h (smaller e (R5KFairSpan.keep (by omega) u h).toValid l)
  | up s _ ih =>
    obtain ⟨V,R,v,_,a,l⟩ := s len pos f g
    have h := History.drop a (by simp; omega)
    obtain ⟨z,b,d⟩ := reflect e (R5KFairSpan.keep (by omega) u h).toValid
      ((R5KFairLevels.extend (by simp; omega) R).trans_le l)
    letI := o
    exact Order.succ_le_iff.mpr ((ih v h d).trans_lt ((typein_lt_typein _).mpr b))
  | lim _ _ cof _ ih =>
    apply le_of_not_gt
    intro l
    obtain ⟨n,h⟩ := cof _ l
    exact h.not_ge (ih n f g e)

theorem readStage (o : OrderD) (n : ℕ) (e : graph.edge (J (15+(n+1))) x.val y) :
    amount n ≤ Graph.pos o x := by
  obtain ⟨W,h,m⟩ := ladderFit 15 n
  have g := ladder_history (15+(n+1))
  have u := R5KFairLevels.one
  rw [← ladder_key] at u e
  rw [h] at g e
  exact readRise o u (by simp [ladder]) (Nat.succ_pos 15) (stripGrowth (lineGrowth 2 1 n).rise).rise m g e

theorem common (o : OrderD) : bound ≤ Graph.pos o graph.a := by
  apply le_of_not_gt
  intro l
  obtain ⟨n,h⟩ := cofinal l
  exact h.not_ge (readStage o n (smaller graph.initial (stage n).toValid (between _).2.le))

theorem localBound (ac : Acc BTBMS.Std.lt tip) : bound < rho ac := by
  letI := order ac
  exact (common (order ac)).trans_lt ((typein_lt_type _ graph.a).trans_le (fits ac))

theorem ordinary (o : IsWellOrder BTBMS.Std BTBMS.Std.lt) :
    letI := o
    bound < typein BTBMS.Std.lt tip ∧ typein BTBMS.Std.lt tip < typein BTBMS.Std.lt fourth ∧
    typein BTBMS.Std.lt fourth < type BTBMS.Std.lt := by
  letI := o
  exact ⟨(localBound (o.wf.apply tip)).trans_eq (rank_eq o),
    (typein_lt_typein _).mpr star_lt,typein_lt_type _ fourth⟩
#print axioms ordinary
end R5KNextHead
