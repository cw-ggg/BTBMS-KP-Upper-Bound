import R5KBandsForceRead

/- 对编译器的世界取子类型。数式合约沿两种分配的两个分支都保留。 -/
set_option autoImplicit false
noncomputable section
namespace R5KBandsForce
open OmegaY.PTO OmegaY.PTO.Gap OmegaY.PTO.Gap.Comp OmegaY.PTO.Gap.Comp.Setup
open R5KWorlds (NumF)
open Aux
variable {K r m L n : ℕ} {X : Type} [LinearOrder X] [WellFoundedLT X]
  {T : Setup K r m L X} {e : ℕ → ℕ} {a : NumF}

abbrev Locked (T : Setup K r m L X) (e : ℕ → ℕ) (a : NumF) := {w : T.State // H T e w true a}

def data (T : Setup K r m L X) (e : ℕ → ℕ) (a : NumF) : Data K r m (Real K r m X) X (Locked T e a) where
  win w := T.Win w.val
  pay i w := T.data.pay i w.val
  ok w := T.data.ok w.val
  name w := T.data.name w.val
  has w := T.data.has w.val

variable {w u : Locked T e a} {v : Store K r m X} {f : X → X} {d : Bool} {p : F K r m}

theorem demand_eq : (data T e a).demand w d v p ↔ T.data.demand w.val d v p := by
  cases d <;> cases p <;> rfl

theorem follow {q : Prices.Price K X} (k : T.Flow w.val u.val f q) (l : r+2 ≤ (ofLex q).1) :
    (data T e a).Push w u (ren K r m f) :=
  ⟨fun h => (k.push l).ok h,fun s h => (k.push l).has s h⟩

omit [WellFoundedLT X] in
theorem enlarge {w : T.State} (i : ℕ) (p : Prices.Price K X) : T.Flow w (T.add w i) id p := by
  refine ⟨add_ren i,?_⟩
  intro q _ x _ z _
  rw [relabel_id]; exact z

def machine (T : Setup K r m L X) (e : ℕ → ℕ) (a : NumF) : Numeric (data T e a) T.P where
  lower h l := T.rules.lower h l
  sub h σ := T.rules.sub h σ
  read h s i := T.rules.read h s i
  write h b i := T.rules.write h b i
  atoms pay no := T.rules.atoms pay no
  invoke ok h b := T.rules.invoke ok h (demand_eq.mp b)
  alloc := by
    intro w v n d p h z ok b c
    apply T.lawOps.alloc d p h z ok
    · intro u f k t a'
      exact b ⟨u,carryHigh w.property k (show r+2 < r+4 by omega)⟩ _
        (follow k (show r+2 ≤ r+4 by omega)) t (demand_eq.mpr a')
    intro u f k t a'
    exact c ⟨u,carryHigh w.property k (show r+2 < r+4 by omega)⟩ _
      (follow k (show r+2 ≤ r+4 by omega)) t a'
  finite j w := T.numeric.finite j w.val
  start h := T.numeric.start h
  small l h := T.numeric.small l h
  allocate := by
    intro w v n d p h z ok b c
    apply Setup.allocate (j:=r+3) (T:=T) d p h z (by omega) ok
    · intro u f k t a'
      exact b ⟨u,carryHigh w.property k (Nat.lt_succ_self _)⟩ _
        (follow k (Nat.le_succ _)) t (demand_eq.mpr a')
    intro u f k t a'
    exact c ⟨u,carryHigh w.property k (Nat.lt_succ_self _)⟩ _
      (follow k (Nat.le_succ _)) t a'
  num _ _ := trivial
  member h l t := T.numeric.member h l t
  yes h m ok pay l := T.numeric.yes h m ok pay l
  no h m ok l := T.numeric.no h m ok l
  outside := .outside
  ext _ := trivial
  fixed := by
    intro w v n d p h z ok b c
    apply T.lawOps.alloc d p h z ok
    · intro u f k t a'
      exact b ⟨u,carryHigh w.property k (show r+2 < r+4 by omega)⟩ _
        (follow k (show r+2 ≤ r+4 by omega)) rfl t (demand_eq.mpr a')
    intro u f k t a'
    exact c ⟨u,carryHigh w.property k (show r+2 < r+4 by omega)⟩ _
      (follow k (show r+2 ≤ r+4 by omega)) rfl t a'
  ticket w x := x ∈ w.val.tickets
  save := by
    intro w v n d p h z ok b c
    apply T.lawOps.alloc d p h z ok
    · intro u f k t a'
      exact b ⟨u,carryHigh w.property k (show r+2 < r+4 by omega)⟩ _
        (follow k (show r+2 ≤ r+4 by omega)) rfl (fun _ j => k.tickets j) t (demand_eq.mpr a')
    intro u f k t a'
    exact c ⟨u,carryHigh w.property k (show r+2 < r+4 by omega)⟩ _
      (follow k (show r+2 ≤ r+4 by omega)) rfl (fun _ j => k.tickets j) t a'
  readTicket ok eq h := T.numeric.readTicket ok eq h
  issue ok eq h pay t := T.numeric.issue ok eq h pay t
  ask := by
    intro w n x tk pay branch
    apply Answer.ask x tk
    intro y l
    obtain ⟨u,f,z,s,_,_⟩ := spawn_static (T:=T) (w:=w.val) pay (T.fixed_lt (r+4) (Nat.lt_succ_self n)) 0
    have h := s.toFlow.extend (add_ren y) rfl
    obtain ⟨b,site,edge⟩ := s.pay
    have m : T.data.pay n (T.add u y) := ⟨b,(add_ren (w:=u) y).sites _
      site (u.below _ site.mem),edge⟩
    have move := branch y l ⟨T.add u y,carryHigh w.property h (show r+2 < r+4 by omega)⟩ _
      (follow h (show r+2 ≤ r+4 by omega)) rfl m (Set.mem_insert _ _)
    exact ⟨u.b,s.lt,by rw [s.eq]; exact move⟩

#print axioms machine
end R5KBandsForce
