import R5KBandsForceGuard
set_option autoImplicit false
noncomputable section
namespace R5KBandsForce
open OmegaY.PTO OmegaY.PTO.Gap OmegaY.PTO.Gap.Comp OmegaY.PTO.Gap.Comp.Setup
open R5KWorlds (NumF)
open R5KWorlds.NumF
open OneY.PairPTO.Calibration
variable {K r m L n : ℕ} {X : Type} [LinearOrder X] [WellFoundedLT X]
  {T : Setup K r m L X} {w u : T.State} {f : X → X} {a b : NumF} {d : Bool}
  {e : ℕ → ℕ} {Q R : Declared.Order} {i : ℕ}

theorem tick (no : ¬T.Win w) (p : T.data.pay (n+1) w) (d : Bool) (a : NumF) :
    ∃ u f, T.Route w u f ∧ ¬T.Win u ∧ T.data.pay n u ∧
      (H T e u d a ∨ ¬duty (T:=T) e u (H T e u) d a) := by
  obtain ⟨v,g,c,h,j,_,b⟩ := attempt (e:=e) no p (T.fixed_lt (r+4) (Nat.lt_succ_self n))
    (show bill T d a < T.ordBudget n from Prod.Lex.lt_iff.mpr (.inl (show r+2 < r+4 by omega)))
    (fun v => T.fixed_fit _ _ v.boundary.high) {T.anchor n}
    (fun _ t => (Finset.mem_singleton.mp t).trans_le (T.A.below _).le)
    (fun _ s => fixed_in _ (s (Finset.mem_singleton_self _))) (by
      intro g eq; unfold relabel fixed; simp only [ofLex_toLex]; congr 2
      funext i; change WithTop.map g (↑(T.anchor n)) = ↑(T.anchor n)
      rw [WithTop.map_coe,eq _ (Finset.mem_singleton_self _)])
  exact ⟨_,_,c.less (T.fixed_lt _ (Nat.zero_lt_succ _)).le,h,j,b⟩

structure Path (T : Setup K r m L X) (w u : T.State) (n : ℕ) : Prop where
  route : ∃ f, T.Route w u f
  no : ¬T.Win u
  pay : T.data.pay n u

theorem Path.act (h : Path T w u (n+1)) (d : Bool) (a : NumF) :
    ∃ v, Path T w v n ∧ (∃ g, T.Route u v g) ∧
      (H T e v d a ∨ ¬duty (T:=T) e v (H T e v) d a) := by
  obtain ⟨v,g,c,no,p,b⟩ := tick (e:=e) h.no h.pay d a
  obtain ⟨_,j⟩ := h.route
  exact ⟨v,⟨⟨_,routeTrans j c⟩,no,p⟩,⟨_,c⟩,b⟩

theorem along (k : T.Route w u f) (h : H T e w d a) : H T e u d a :=
  carryHigh h k (show r+2 < r+4 by omega)

theorem Path.fail (h : Path T w u (n+1)) (b : H T e u false a) :
    ∃ v, Path T w v n ∧ ¬duty (T:=T) e v (H T e v) true a := by
  obtain ⟨v,j,⟨_,k⟩,t|t⟩ := h.act (e:=e) true a
  · exact (conflict j.no t (along k b)).elim
  exact ⟨_,j,t⟩

theorem against (l : ¬T.Win w) (h : H T e w true (.imp a b))
    (x : H T e w true a) (y : H T e w false b) : False := by
  obtain ⟨_,_,k,_,_,t⟩ := expose l h
  exact t (carry x k (child _ _ (Nat.lt_succ_of_le (le_max_left ..))))
    (carry y k (child _ _ (Nat.lt_succ_of_le (le_max_right ..))))

theorem Path.dec (h : Path T w u (n+1)) (a : NumF) :
    ∃ v, Path T w v n ∧ (∃ g, T.Route u v g) ∧
      (H T e v false a ∨ H T e v true a) := by
  obtain ⟨v,j,k,t|t⟩ := h.act (e:=e) false a
  · exact ⟨v,j,k,.inl t⟩
  exact ⟨v,j,k,.inr (not_not.mp t)⟩

theorem smaller (loss : ¬T.Win w) (pay : T.data.pay 32 w) (tk : e i ∈ w.tickets)
    (bad : H T e w true (noneLeast Q)) :
    ∃ v y, Path T w v 24 ∧ Q.full.lt y i ∧ e y ∈ v.tickets := by
  obtain ⟨v,f,s,no,c,pos|t⟩ := tick (e:=e) loss pay true (.num i)
  case inr => exact (t (s.tickets tk)).elim
  have z : Path T w v 31 := ⟨⟨f,s⟩,no,c⟩
  obtain ⟨_,z1,⟨_,a⟩,n|p⟩ := z.dec (e:=e) (excludes Q i)
  · obtain ⟨_,_,k,_,_,u⟩ := expose z1.no (along a (along s bad))
    exact (u i (carry n k (child _ _ (show 4 < 5 by decide)))).elim
  obtain ⟨_,z2,⟨_,b⟩,n|q⟩ := z1.dec (e:=e) (.imp (least Q i) (.test False))
  · exact (against z2.no (along b p) (along b (along a pos)) n).elim
  obtain ⟨_,z3,⟨_,c⟩,n|p⟩ := z2.dec (e:=e) (.test False)
  case inr => exact (truth z3.no p).elim
  obtain ⟨_,z4,⟨_,d⟩,no|p⟩ := z3.dec (e:=e) (least Q i)
  case inr => exact (against z4.no (along d (along c q)) p (along d n)).elim
  obtain ⟨a,z5,t⟩ := z4.fail no
  change ¬∀ y, ¬H T e a false (.imp (.num y) (.test (¬Q.full.lt y i))) at t
  push Not at t
  obtain ⟨y,t⟩ := t
  obtain ⟨b,z6,u⟩ := z5.fail t
  change ¬(H T e b true (.num y) → ¬H T e b false (.test (¬Q.full.lt y i))) at u
  push Not at u
  obtain ⟨_,_,g⟩ := z6.fail u.2
  have ticket := member z6.no u.1
  have lt : Q.full.lt y i := not_not.mp g
  exact ⟨b,y,⟨z6.route,z6.no,T.rules.lower (by decide : 24 ≤ 25) z6.pay⟩,lt,ticket⟩

def Local (Q R : Declared.Order) (e : ℕ → ℕ) (i : ℕ) :=
  ∀ x, ¬R.full.lt (e i) x → ∃ j, e j = x ∧ ∀ y, Q.full.lt y j → R.full.lt (e y) x

theorem impossible (T : Setup K r m L X) (codes : Local Q R e i)
    (h : Found (machine T e (noneLeast Q)) R.full 8 (e i)) : False := by
  obtain ⟨u,x,l,old,tk,g⟩ := h
  have cap : ¬R.full.lt (e i) x := by
    intro lt
    exact g u ⟨id,id⟩ ⟨fun a => a,fun _ a => a⟩ rfl (l.lower (by decide)) _ lt old
  obtain ⟨j,rfl,mono⟩ := codes x cap
  obtain ⟨v,y,t,lt,z⟩ := smaller (i:=j) l.loss l.cost tk u.property
  obtain ⟨_,k⟩ := t.route
  exact g ⟨v,along k u.property⟩ _ (follow k (show r+2 ≤ r+4 by omega)) rfl
    ⟨t.pay,t.no⟩ _ (mono y lt) z

theorem close (codes : Local Q R e i) (proof : Aux.Refute (Aux.theory T.sig) (Aux.target R.full))
    (pay : ∀ n, T.data.pay n w) (loss : ¬T.Win w) (tk : e i ∈ w.tickets)
    (bad : H T e w true (noneLeast Q)) : False := by
  let a := noneLeast Q
  have c := Data.tableau T.rules T.supplies proof
  have b := T.comprehension 0 1 (Aux.F.atom (.mem 0 0)).neg (by
    simp [Aux.F.neg,Aux.F.bot,Aux.F.free,Aux.Atom.used])
  have d : (data T e a).contradiction (Aux.target R.full) := by
    obtain ⟨k,h⟩ := c
    exact ⟨k,fun u => h u.val⟩
  have h : (data T e a).supplies (Aux.F.compre 0 1 (Aux.F.atom (.mem 0 0)).neg) := by
    obtain ⟨k,h⟩ := b
    exact ⟨k,fun u => h u.val⟩
  obtain ⟨n,z⟩ := guarded (machine T e a) 8 h d
  obtain ⟨u,f,x,s,_,_⟩ := spawn_static (T:=T) (w:=w) (pay (n+1))
    (T.fixed_lt (r+4) (Nat.lt_succ_self n)) 0
  let v : Store K r m X := ⟨fun _ => 0,fun _ => .outside,fun _ => x⟩
  have ok : Ready u u.b v := by
    intro j _
    cases j with
    | num | set => trivial
    | ord => exact name s.new
  exact impossible T codes (z ⟨u,carryHigh bad s.toFlow (show r+2 < r+4 by omega)⟩ v _
    s.pay ok (s.tickets tk) (fun a => loss (s.raise a)))

#print axioms close
end R5KBandsForce
