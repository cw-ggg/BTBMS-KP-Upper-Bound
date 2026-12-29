import R5KWorldsRead

/-! Support-free fees are actual generated prices. A rule can choose its
next fee after reading a numeral. No finite bound on that numeral is needed. -/
set_option autoImplicit false
namespace R5KWorlds.NumF
open R5KTriple R5KCollapse QB QB.History
variable {n : ℕ} {P : Route n} {L k : ℕ} {a : NumF} {p q r : Price}

structure Fee (L : ℕ) (p : Price) : Prop where
  fits : Price.FitsAt 0 p
  above : Price.top (2*L+2) < p

def NextFee (L : ℕ) (q r : Price) := Fee L r ∧ r < q

noncomputable def value (P : Route n) (q : Price) := rename (fun _ => P.last) q.word

theorem val_top (P : Route n) (k : ℕ) : value P (Price.top k) = Z k := rename_Z _ _

theorem Fee.none (f : Fee L p) : Closed p.word := fun i h => (Nat.not_lt_zero i) (f.fits i h)

theorem Fee.closed (f : Fee L p) : Closed (value P p) := by
  intro x h
  obtain ⟨i,m,_⟩ := rename_visible.mp h
  exact f.none i m

theorem Fee.legal (f : Fee L p) : Legal (value P p) :=
  Legal.rename (U := p.word) p.gen fun i _ h => (f.none i h).elim

theorem price_lt (f : Closed p.word) (h : p < q) : Cheaper (value P p) (value P q) :=
  rename_inc (Price.lt_iff.mp h) fun i _ hi => (f i hi).elim

theorem Fee.small (f : Fee L p) (s : Bool) (h : a.depth ≤ L) :
    Cheaper ((book P).price s a) (value P p) := by
  change Cheaper (Z (cost s a)) (value P p)
  rw [← val_top]
  apply price_lt (p := Price.top (cost s a)) (invisible_Z _)
  exact lt_of_le_of_lt (top_increasing.monotone (by unfold cost; split <;> omega)) f.above

theorem Fee.budget (f : Fee L q) (e : NextFee L q r) : Budget (value P q) (value P r) := by
  refine ⟨f.closed,e.1.closed,e.1.legal,?_,price_lt e.1.none e.2⟩
  rw [← val_top]
  exact price_lt (invisible_Z _) ((top_increasing (by omega)).trans e.1.above)

theorem Fee.cap (f : Fee L r) (h : a.depth ≤ L) : Syntax.Cost (book P) a (value P r) :=
  ⟨⟨_,.nil⟩,f.small true h,hi false a,sign a,f.small false h⟩

theorem outer_fee (L k : ℕ) : Fee L (Price.top (bank L k)) :=
  ⟨Price.top_fits _ _,top_increasing (by unfold bank; omega)⟩

abbrev Context := Set (Bool × NumF)

def Real (ρ : ℕ → Ordinal.{0}) (o : IsWellOrder P.Name (· < ·)) (L : ℕ) (w : World P)
    (Γ : Context) := ∀ {s a}, (s,a) ∈ Γ → a.depth ≤ L ∧ H ρ o w s a

variable {Γ : Context} {ρ : ℕ → Ordinal.{0}} {o : IsWellOrder P.Name (· < ·)} {w v : World P}

theorem Real.extend (u : Real ρ o L w Γ) {s : Bool} (h : a.depth ≤ L) (t : H ρ o w s a) :
    Real ρ o L w (insert (s,a) Γ) := by
  intro b d j
  rcases Set.mem_insert_iff.mp j with e|m
  · cases e; exact ⟨h,t⟩
  exact u m

theorem Real.carry (u : Real ρ o L w Γ) (j : Fee L q) {f}
    (e : Keep w v (value P q) f) : Real ρ o L v Γ := by
  intro s a h
  obtain ⟨d,t⟩ := u h
  exact ⟨d,t.carry e (j.small s d)⟩

end R5KWorlds.NumF
