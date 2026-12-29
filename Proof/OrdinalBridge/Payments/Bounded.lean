import OrdinalBridge.Payments.Clock

/-! Real payments for every edge whose target fits a prescribed width. -/
set_option autoImplicit false
namespace WeakRelay.LinkFair.Incoming
open OmegaY YNext.TreeBook
open YNext.TreeBook.Table.Ledger (Travel)
open Projection (text work)
open IBLP.Shift (R)
noncomputable section
variable {E P N K n m c x y u r d v M : ℕ} {F G H : Frame} {a : Row}
  {z w : ℕ → List ℕ} {X Y Z : IBLP.Diagram}

def allot (K E N : ℕ) := budget K (extra K E N) N 0

theorem trim (h : n<H.width) (b : H.width≤N) (o : Sound H K) (g : Grid H K (extra K E N) z)
    (p : IBLP.Path IBLP.D X) (f : Board X (text z H.width) (m+1)) :
    Grid (shorten H n) K E z ∧ Board X (text z n) (m+1) ∧ Source X (text z n) := by
  refine ⟨fun x l => (g _ (lt_trans l h)).retain ((lt_trans l h).trans_le b) rfl rfl,?_⟩
  obtain ⟨v,L,e,l⟩ := (g n h).first o h
  have pos : 0<v := (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)).trans_le l
  obtain ⟨i,iv⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [text_part z h.le,part,show H.width-n=H.width-n-1+1 by omega,List.range'_succ,
    List.flatMap_cons,e,iv,List.cons_append] at f
  exact f.reserve p

/-- The first physical descent funds the *entire* alignment, travel, and
release. The discarded column then funds future requests of unbounded length. -/
def Payment (K E N : ℕ) (F : Frame) (X : IBLP.Diagram) (z : ℕ → List ℕ)
    (G : Frame) (Y : IBLP.Diagram) (w : ℕ → List ℕ) :=
  ∃ (A B H : Frame) (e : YNext.TreeBook.Edits K 0 F A) (c S : ℕ) (_ : Stroke B H K c S 2),
    Travel K A B ∧ S+1=B.width ∧ G=shorten H B.width ∧ H.width≤N ∧
    ∃ U V t i, IBLP.Path X U ∧ R U<R X ∧ Trace (budget K (extra K E N) N A.width) e U z V t ∧
      Route K (extra K E N) N A V t H Y w i ∧ Board Y (text w H.width) 1

theorem Payment.path (h : Payment K E N F X z G Y w) : IBLP.Path X Y ∧ R Y<R X := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,p,q,t,u,_⟩ := h
  exact ⟨p.trans (t.runs.path.trans u.runs.path),u.runs.le.trans_lt (t.runs.le.trans_lt q)⟩

theorem down (d : Down K G F) (b : G.width≤M) (g : Grid F K (allot K E (2*M)) z)
    (s : Source X (text z F.width)) :
    ∃ Y w, Payment K E (2*M) F X z G Y w ∧ Grid G K E w ∧
      Board Y (text w G.width) 1 ∧ Source Y (text w G.width) := by
  obtain ⟨A,B,⟨e⟩,t,h⟩ := d
  obtain ⟨H,c,S,eq,⟨p⟩,rfl,q⟩ := h.nonempty
  change B.width≤M at b
  have bd : H.width≤2*M := by rw [p.size];omega
  let P := extra K E (2*M)
  obtain ⟨i,v⟩ := travel (t.thenDo (.step p)) bd P
  obtain ⟨U,l,r,j⟩ := s.fund (work e+i)
  rw [Nat.add_assoc] at j
  have g' : Grid F K (budget K P (2*M) A.width) z := by
    apply g.weaken
    unfold allot budget
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
  obtain ⟨V,y,k,a,f,_⟩ := replay e g' (s.valid.trans l) j
  have ok := (s.valid.trans l).trans k.runs.path
  obtain ⟨Y,w,u,g'',f'⟩ := v a ok f
  have gp : Grid H K P w := g''.weaken (Nat.le_add_right _ _)
  exact ⟨Y,w,⟨A,B,H,e,c,S,p,t,eq,rfl,bd,U,V,y,i,l,r,k,u,f'⟩,
    trim q bd p.target.toSound gp (ok.trans u.runs.path) f'⟩

def funds (K M : ℕ) (F : Frame) := clock K M F * ((2*M+1)*((K+1)^(2*M)+1))

theorem funds_le (d : Down K G F) (b : G.width≤M) :
    allot K (funds K M G) (2*M) ≤ funds K M F := by
  have q := Nat.mul_le_mul_right ((2*M+1)*((K+1)^(2*M)+1)) (down_drop d b).2
  rw [Nat.succ_mul, Nat.succ_mul (2*M)] at q
  unfold funds allot budget extra pool
  rw [Nat.sub_zero,Nat.succ_mul (2*M)];omega

def State (K M : ℕ) (F : Frame) (X : IBLP.Diagram) :=
  ∃ z, Grid F K (funds K M F) z ∧ Source X (text z F.width)

theorem advance (t : State K M F X) (d : Down K G F) (b : G.width≤M) :
    ∃ Y, IBLP.Path X Y ∧ R Y < R X ∧ State K M G Y := by
  obtain ⟨z,g,f⟩ := t
  obtain ⟨Y,w,h,o,_,s⟩ := down d b (g.weaken (funds_le d b)) f
  exact ⟨Y,h.path.1,h.path.2,w,o,s⟩

def Bounded (K M : ℕ) (G F : Frame) := Down K G F ∧ G.width≤M

theorem bounded_finite (K M : ℕ) (F : Frame) :
    ∃ h : Acc (Bounded K M) F, h.rank ≤ (clock K M F : Ordinal) := by
  generalize e : clock K M F = n
  induction n using Nat.strongRecOn generalizing F with
  | ind n ih =>
    have step (G : Frame) (l : Bounded K M G F) : ∃ h : Acc (Bounded K M) G, h.rank < (n : Ordinal) := by
      have d := (down_drop l.1 l.2).2.trans_eq e
      obtain ⟨h,u⟩ := ih _ d G rfl
      exact ⟨h,u.trans_lt (Nat.cast_lt.mpr d)⟩
    refine ⟨.intro F (fun G d => (step G d).choose),?_⟩
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    exact fun i => Order.succ_le_iff.mpr (step i.val i.property).choose_spec

theorem physical_bound (t : State K M F X) : ∃ h : Acc (Bounded K M) F, h.rank ≤ R X := by
  generalize e : R X = r
  induction r using WellFoundedLT.induction generalizing F X with
  | ind r ih =>
    have z (G : Frame) (d : Bounded K M G F) : ∃ h : Acc (Bounded K M) G, h.rank < r := by
      obtain ⟨Y,_,b,g⟩ := advance t d.1 d.2
      obtain ⟨h,q⟩ := ih (R Y) (b.trans_eq e) g rfl
      exact ⟨h,q.trans_lt (b.trans_eq e)⟩
    refine ⟨.intro F (fun G d => (z G d).choose),?_⟩
    rw [Acc.rank_eq,Ordinal.iSup_le_iff]
    exact fun i => Order.succ_le_iff.mpr (z i.val i.property).choose_spec

def initialFunds (K M : ℕ) := ((M+1)*chunk K M) * ((2*M+1)*((K+1)^(2*M)+1))

def index (K M : ℕ) := mark K (initialFunds K M) 23 K

/-- One seed index works for every number of bands and every history within
M columns. The initial diagrams, like the upstream trees, may depend on r. -/
theorem bounded_initial (K M r : ℕ) (h : 23≤M) :
    ∃ X, IBLP.Path (IBLP.Shift.F (index K M)) X ∧ R X<R (IBLP.Shift.F (index K M)) ∧
      State K M (YNext.TreeBook.initial K r) X ∧
      ∃ h : Acc (Bounded K M) (YNext.TreeBook.initial K r), h.rank ≤ R X := by
  have l : funds K M (YNext.TreeBook.initial K r) ≤ initialFunds K M := by
    apply Nat.mul_le_mul_right
    rw [clock,Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (pen_bound K h).le
  obtain ⟨X,p,q,g,s⟩ := start K (initialFunds K M) 23 (2*(r+1)+1)
  have t : State K M (YNext.TreeBook.initial K r) X := ⟨_,g.weaken l,s⟩
  exact ⟨X,p,q,t,physical_bound t⟩

#print axioms trim
#print axioms down
#print axioms advance
#print axioms bounded_finite
#print axioms physical_bound
#print axioms bounded_initial
end
end WeakRelay.LinkFair.Incoming
