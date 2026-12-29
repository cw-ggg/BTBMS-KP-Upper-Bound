import R5KWorldsEmbed

/-! Local tableaux for name-bearing tags, including the guard and allocation
steps of bounding. A premise may inspect the actual placement and syntax.
Neither ranks nor truth of arbitrary sentences occur in these rules. -/
set_option autoImplicit false
namespace R5KWorlds.Syntax
open R5KTriple R5KCollapse QB QB.History
variable {n : ℕ} {P : Route n} {T : Type}

abbrev Branch (T : Type) := Set (Bool × T)

def moved (B : Syntax P T) (q : Word P.Name) (Γ : Branch T) (f : P.Name → P.Name) : Branch T :=
  {a | ∃ t, (a.1,t) ∈ Γ ∧ Cheaper (B.price a.1 t) q ∧ a.2 = B.move f t}

inductive Proof (B : Syntax P T) : World P → Word P.Name → Branch T → Prop where
  | clash {w q Γ a} : (true,a) ∈ Γ → (false,a) ∈ Γ → Cheaper (Z 0) (B.price false a) →
      Cheaper (B.price true a) (B.price false a) → Proof B w q Γ
  | imp {w q Γ t a u} : (true,t) ∈ Γ → (true,a) ∈ Γ → (false,u) ∈ Γ →
      Cheaper (Z 0) (B.price true t) → Cheaper (B.price true a) (B.price true t) →
      Cheaper (B.price false u) (B.price true t) →
      (∀ f, B.view (B.move f t) = .imp (B.move f a) (B.move f u)) → Proof B w q Γ
  | all {w q Γ t a} : (true,t) ∈ Γ → (false,a) ∈ Γ → Cheaper (Z 0) (B.price true t) →
      Cheaper (B.price false a) (B.price true t) →
      (∀ v f, Full w v f → ∃ acts, B.view (B.move f t) = .all acts ∧ acts v (B.move f a)) →
      Proof B w q Γ
  | call {w q Γ t a} : (true,t) ∈ Γ → (false,a) ∈ Γ → Cheaper (Z 0) (B.price true t) →
      Cheaper (B.price false a) (B.price true t) →
      (∀ f, B.view (B.move f t) = .call (B.move f a)) → Proof B w q Γ
  | falseTest {w q Γ t} : (true,t) ∈ Γ → Cheaper (Z 0) (B.price true t) →
      (∀ v f, Full w v f → B.view (B.move f t) = .test False) → Proof B w q Γ
  | trueTest {w q r Γ t} : (false,t) ∈ Γ → Budget q r → Cost B t r →
      (∀ v f, Full w v f → B.view (B.move f t) = .test True) → Proof B w q Γ
  | num {w q r Γ t i} : (false,t) ∈ Γ → Budget q r → Cost B t r → i ∈ w.A →
      (∀ f, B.view (B.move f t) = .member i) → Proof B w q Γ
  | cut {w q r Γ t} : Budget q r → B.Ready w t → Legal (B.price false t) →
      Cheaper (B.price false t) r →
      (∀ v f, Keep w v q f → ∀ b, Proof B v r (insert (b,B.move f t) (B.moved q Γ f))) →
      Proof B w q Γ
  | negImp {w q r Γ t a u} : (false,t) ∈ Γ → Budget q r → Cost B t r →
      (∀ f, B.view (B.move f t) = .imp (B.move f a) (B.move f u)) →
      (∀ v f, Keep w v q f → Proof B v r
        (insert (false,B.move f u) (insert (true,B.move f a) (B.moved q Γ f)))) → Proof B w q Γ
  | negAll {w q r Γ t} {acts : (P.Name → P.Name) → World P → T → Prop} :
      (false,t) ∈ Γ → Budget q r → Cost B t r → (∀ f, B.view (B.move f t) = .all (acts f)) →
      (∀ v f, Keep w v q f → ∀ a, acts f v a → Proof B v r (insert (false,a) (B.moved q Γ f))) →
      Proof B w q Γ
  | negCall {w q r Γ t a} : (false,t) ∈ Γ → Budget q r → Cost B t r →
      (∀ f, B.view (B.move f t) = .call (B.move f a)) →
      (∀ v f, Keep w v q f → Proof B v r (insert (false,B.move f a) (B.moved q Γ f))) → Proof B w q Γ
  | lower {w q r Γ} : Budget q r → Proof B w r Γ → Proof B w q Γ
  | fresh {w q r Γ} (I : Finset (Word Unit)) : Budget q r →
      (∀ v c f z x, Allocation w v c q r I f z x → Proof B v r (B.moved q Γ f)) → Proof B w q Γ
  | protect {w q g Γ c} : c ∈ w.S → E P g c w.d → Cheaper (Z 0) g →
      (∀ v f, Keep w v g id → Keep w v g f → v.d = w.d → v.A = w.A →
        (∀ a ∈ w.S, f a < c) → (∀ a ∈ w.S, a < c → f a = a) →
        Proof B v q (Γ ∪ B.moved g Γ f)) → Proof B w q Γ

variable {B : Syntax P T} {w v : World P} {q g : Word P.Name} {Γ : Branch T}
  {ρ : ℕ → Ordinal.{0}} {o : IsWellOrder P.Name (· < ·)}

def Matches (B : Syntax P T) (ρ : ℕ → Ordinal.{0}) (o : IsWellOrder P.Name (· < ·))
    (w : World P) (Γ : Branch T) := ∀ {b t}, (b,t) ∈ Γ → B.Holds ρ o w b t

theorem Matches.add (h : B.Matches ρ o w Γ) {b t} (e : B.Holds ρ o w b t) :
    B.Matches ρ o w (insert (b,t) Γ) := by
  intro s a m
  rcases Set.mem_insert_iff.mp m with l|l
  · cases l; exact e
  exact h l

theorem Matches.image (h : B.Matches ρ o w Γ) {f} (k : Keep w v q f) :
    B.Matches ρ o v (B.moved q Γ f) := by
  intro b t m
  obtain ⟨a,i,l,e⟩ := m
  change t = B.move f a at e
  rw [e]; exact (h i).carry k l

theorem Holds.stay {b t} (h : B.Holds ρ o w b t) (k : Full w v id) (same : v.d = w.d) :
    B.Holds ρ o v b t := by
  obtain ⟨x,j,u,i,e,d⟩ := holds_iff.mp h
  have a := u.carry k (whole j)
  have c := d.carry k (whole j)
  rw [B.identity] at a c
  exact holds_iff.mpr ⟨x,k.mem (whole j),a,k.shapes i,by rw [same]; exact e,c⟩

theorem Proof.closed (m : Moves P) (t : B.Proof w q Γ) (l : Lose ρ (index o) w)
    (pay : Pay w q) (u : B.Matches ρ o w Γ) : False := by
  induction t with
  | clash x y h c => exact conflict m l (u x) (u y) h c
  | imp t x y h a b e => exact against_imp m l (u t) h (u x) (u y) a b e
  | all t x h a e => exact against_all m l (u t) h (u x) a e
  | call t x h a e => exact against_call m l (u t) h (u x) a e
  | falseTest x h e =>
    obtain ⟨v,f,k,_,l',d⟩ := expose m l (u x) h
    simp only [duty,if_true,e v f k.toPlace,false_or] at d
    exact d l'
  | trueTest x d c e =>
    obtain ⟨v,f,k,_,no⟩ := fail_pos m l pay d (u x) c
    simp only [duty,if_true,e v f k.toPlace] at no
    exact no (.inl trivial)
  | num x d c i e =>
    obtain ⟨v,f,k,_,no⟩ := fail_pos m l pay d (u x) c
    simp only [duty,if_true,e] at no
    exact no (k.nums i)
  | cut d h a b _ ih =>
    obtain ⟨v,f,k,r⟩ := decide_tag m l pay d h a b
    rcases r with r|r <;> exact ih v f k.toKeep _ k.lose k.pay (Matches.add (u.image k.toKeep) r)
  | negImp x d c e _ ih =>
    obtain ⟨v,f,k,a,b⟩ := neg_imp m l pay d (u x) c e
    exact ih v f k.toKeep k.lose k.pay (Matches.add (Matches.add (u.image k.toKeep) a) b)
  | negAll x d c e _ ih =>
    obtain ⟨v,f,k,a,z,b⟩ := neg_all m l pay d (u x) c e
    exact ih v f k.toKeep a z k.lose k.pay (Matches.add (u.image k.toKeep) b)
  | negCall x d c e _ ih =>
    obtain ⟨v,f,k,b⟩ := neg_call m l pay d (u x) c e
    exact ih v f k.toKeep k.lose k.pay (Matches.add (u.image k.toKeep) b)
  | lower d _ ih =>
    obtain ⟨a,h,e⟩ := pay
    exact ih l ⟨a,h,e.lower m.fair d.valid d.lt (fun _ i => (d.lower _ i).elim)⟩ u
  | fresh I d _ ih =>
    obtain ⟨c,h,e⟩ := pay
    obtain ⟨v,f,z,x,k⟩ := m.triple h e d.upper d.lower d.valid d.high d.lt I
    exact ih v c f z x k (k.lose (increasing o).monotone l) k.pay (u.image k.toKeep)
  | protect h e high _ ih =>
    obtain ⟨v,f,d,a,_,s,k,low,fixed⟩ := R5KTriple.protect m.fair h e high
    obtain ⟨y,j,r⟩ := pay
    apply ih v f s k d a low fixed
    · intro i hi; rw [a] at hi; rw [d]; exact l _ hi
    · exact ⟨y,s.mem (whole j),by rw [d]; exact r⟩
    intro b t x
    rcases x with x|x
    · exact (u x).stay s.toPlace d
    exact u.image k x

#print axioms Proof.closed
end R5KWorlds.Syntax
