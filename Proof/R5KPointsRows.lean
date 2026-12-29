import R5KPointsData
import R5KVectorStage
namespace R5KPoints
open GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : X → U}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z : U}
open R5KVector
variable [Nonempty U] {D : Stage V a k}

theorem check_edge (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) (s : Term Γ f3)
    (t : Term Γ f4) : Def V Γ (fun z => Edge V (f0 z) (f1 z) (f2 z) (f3 z) (f4 z)) := by
  unfold Edge; kp_form

theorem check_place (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => Place V (f0 z) (f1 z) (f2 z)) := by
  unfold Place; kp_form; exact check_Vec v u w

theorem check_template (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) (s : Term Γ f3) :
    Def V Γ (fun z => Template V (f0 z) (f1 z) (f2 z) (f3 z)) := by
  unfold Template; kp_form; exact check_Vec u v s

theorem check_atom (D : Stage V a k)
    (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) (s : Term Γ f3) (t : Term Γ f4)
    (l : Term Γ f5) (m : Term Γ f6) (o : Term Γ f7) :
    Def V Γ (fun z => Atom D (f0 z) (f1 z) (f2 z) (f3 z) (f4 z) (f5 z) (f6 z) (f7 z)) := by
  unfold Atom Eval Edge; kp_form

structure Stock (D : Stage V a k) where
  tuples : U
  forms : U
  tup : Val.Domain V D.labels tuples
  form : ∀t, Mem V t forms ↔ Vec V D.C.omega k t

theorem stock (D : Stage V a k) : Nonempty (Stock D) := by
  obtain ⟨y,p⟩ := D.C.valuations D.labels
  obtain ⟨z,q⟩ := vectors D.C D.C.omega D.len
  exact ⟨y,z,p,q⟩

namespace Stock
variable (B : Stock D)

omit [Nonempty U] in
theorem has (l : Mem V b D.labels) (m : Mem V n D.C.omega) (u : Place V n b f) :
    Mem V f B.tuples := (B.tup.1 _).mpr
  ⟨n,fun _ h => D.C.least.2 _ h _ m,u.1.1,fun _ _ e => D.label_ord.1 _ l _ (u.1.2 _ _ e)⟩

def Read (g q x b n f h : U) :=
  Place V n x h ∧ Freeze V n x f h ∧ ∀ t, Mem V t B.forms → Template V D.C.omega k n t →
    ∀ i, Mem V i n → ∀ j, Mem V j D.C.omega → Upto V n j →
    ∀ r, Mem V r D.keys → Atom D g n f b t i j r →
    (j=n → R5KVector.Earlier V D.alphabet k r q) → ∃ s, Mem V s D.keys ∧ Atom D g n h x t i j s

set_option maxHeartbeats 800000 in
theorem check_read (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) (s : Term Γ f3)
    (t : Term Γ f4) (l : Term Γ f5) (m : Term Γ f6) :
    Def V Γ (fun z => B.Read (f0 z) (f1 z) (f2 z) (f3 z) (f4 z) (f5 z) (f6 z)) := by
  unfold Read Freeze; kp_form
  all_goals first | apply check_place | apply check_template | apply check_atom | apply R5KVector.check_Earlier
  all_goals kp_form

theorem read_iff (l : Mem V n D.C.omega) : B.Read g q x b n f h ↔ Replay D g q x b n f h := by
  constructor
  · rintro ⟨a,b,p⟩
    refine ⟨a,b,fun t m i u j e => p _ ((B.form _).mpr m.1) m _ u _ ?_ e⟩
    exact e.elim (fun v => D.C.ord.1 _ l _ v) (fun h => h.symm ▸ l)
  exact fun ⟨a,b,p⟩ => ⟨a,b,fun _ _ m _ u _ _ => p _ m _ u _⟩

def Body (g q x b : U) :=
  Mem V x b ∧ ∀ n, Mem V n D.C.omega → ∀ f, Mem V f B.tuples → Place V n b f →
    ∃ h, Mem V h B.tuples ∧ B.Read g q x b n f h

def op (s x g : U) := ∃ b, Mem V b D.labels ∧ ∃ q, Mem V q D.keys ∧
  Graph.Pair V s b q ∧ B.Body g q x b

theorem check_op (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => B.op (f0 z) (f1 z) (f2 z)) := by
  unfold op Body; kp_form
  all_goals first | apply check_place | apply check_read
  all_goals kp_form

end Stock

def Row (D : Stage V a k) (g q x b : U) :=
  Mem V x b ∧ ∀ n, Mem V n D.C.omega → ∀ f, Place V n b f → ∃ h, Replay D g q x b n f h

def Rows (D : Stage V a k) (g : U) :=
  ∀ b, Mem V b D.labels → ∀ q, Mem V q D.keys → ∀ x, Mem V x D.labels →
    (Edge V D.d g q x b ↔ Row D g q x b)

theorem Stock.op_iff (B : Stock D) (bl : Mem V b D.labels) (qk : Mem V q D.keys)
    (p : Graph.Pair V s b q) (xl : Mem V x D.labels) : B.op s x g ↔ Row D g q x b := by
  constructor
  · rintro ⟨b',_,q',_,v,m,l⟩
    obtain ⟨rfl,rfl⟩ := v.injective p
    refine ⟨m,?_⟩
    intro n nw f t
    obtain ⟨h,_,e⟩ := l n nw f (B.has bl nw t) t
    exact ⟨h,(B.read_iff nw).mp e⟩
  rintro ⟨m,l⟩
  refine ⟨_,bl,_,qk,p,m,?_⟩
  intro n nw f _ t
  obtain ⟨h,e⟩ := l n nw f t
  exact ⟨h,B.has xl nw e.1,(B.read_iff nw).mpr e⟩

def Past (D : Stage V a k) (s g h : U) := ∀j, Mem V j D.d → Graph.Entry V D.r j s →
  ∀y, Mem V y D.labels → (Graph.Entry V g j y ↔ Graph.Entry V h j y)

omit [Nonempty U] in
theorem Past.symm (u : Past D s g h) : Past D s h g := fun _ m l _ p => (u _ m l _ p).symm

omit [Nonempty U] in
theorem Past.transfer (u : Past D s g h) (m : Mem V s D.d) (p : Graph.Pair V s b q)
    (v : Atom D g n f e t i j r)
    (lt : ∀ y, Mem V y e → Mem V y b)
    (cap : j=n → Mem V e b ∨ e=b ∧ R5KVector.Earlier V D.alphabet k r q)
    (w : Place V n e f) : Atom D h n f e t i j r := by
  obtain ⟨eval,x,xl,fx,y,yl,l,z,zd,zy,entry⟩ := v
  refine ⟨eval,x,xl,fx,y,yl,l,z,zd,zy,(u _ zd ((D.cmp zd m zy p).mpr ?_) _ xl).mp entry⟩
  rcases l with ⟨_,fy⟩|⟨eq,rfl⟩
  · exact .inl (lt _ (w.1.2 _ _ fy))
  exact cap eq

omit [Nonempty U] in
theorem Past.row (u : Past D s g h) (m : Mem V s D.d) (p : Graph.Pair V s b q)
    (bl : Mem V b D.labels) (l : Row D g q x b) : Row D h q x b := by
  refine ⟨l.1,?_⟩
  intro n nw f w
  obtain ⟨a,v,r,o⟩ := l.2 n nw f w
  refine ⟨a,v,r,?_⟩
  intro t tt i im j jm z zk atom early
  have old := u.symm.transfer m p atom (fun _ e => e) (fun e => .inr ⟨rfl,early e⟩) w
  obtain ⟨y,yk,b0⟩ := o _ tt _ im _ jm _ zk old early
  exact ⟨y,yk,u.transfer m p b0 (D.label_ord.2 _ bl _ l.1) (fun _ => .inl l.1) v⟩

def Stock.machine (B : Stock D) : Recursor V D.d D.r D.labels where
  op := B.op
  test := B.check_op
  past := by
    intro s x g h m xl u
    obtain ⟨b,bl,q,qk,p⟩ := (D.dom _).mp m
    have v : Past D s g h := u
    rw [B.op_iff bl qk p xl,B.op_iff bl qk p xl]
    exact ⟨v.row m p bl,v.symm.row m p bl⟩

theorem solve (D : Stage V a k) : ∃g, Rows D g := by
  obtain ⟨B⟩ := stock D
  obtain ⟨g,e⟩ := D.solve B.machine
  refine ⟨g,?_⟩
  intro b bl q qk x xl
  constructor
  · rintro ⟨s,m,p,v⟩
    exact (B.op_iff bl qk p xl).mp ((e _ m _ xl).mp v)
  intro l
  have p := D.C.kp.facts.pair_spec b q
  have m := D.has bl qk p
  exact ⟨_,m,p,(e _ m _ xl).mpr ((B.op_iff bl qk p xl).mpr l)⟩

theorem Rows.weaken (rows : Rows D g) (bl : Mem V b D.labels) (qk : Mem V q D.keys)
    (xl : Mem V x D.labels) (h : Edge V D.d g q x b) (rk : Mem V r D.keys)
    (u : R5KVector.Earlier V D.alphabet k r q) : Edge V D.d g r x b := by
  obtain ⟨l,w⟩ := (rows _ bl _ qk _ xl).mp h
  apply (rows _ bl _ rk _ xl).mpr
  refine ⟨l,?_⟩
  intro n nw f p
  obtain ⟨y,a0,b0,t⟩ := w _ nw _ p
  refine ⟨y,a0,b0,?_⟩
  intro z zz i im j jm s sk v e
  exact t _ zz _ im _ jm _ sk v fun h =>
    R5KVector.Earlier.trans D.C.kp D.alpha_ord D.len_ord ((D.key _).mp rk) (e h) u

end
end R5KPoints
