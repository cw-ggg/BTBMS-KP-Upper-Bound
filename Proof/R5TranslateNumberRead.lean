import R5TranslateNumberState
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateNumber
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5TranslateVerified
open R5TranslateEnd (mark digits)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
  [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L))
  {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
open R5AdmissibleSemantics (TrueLine fits_iff node_iff imp_iff)
open R5TranslatePool (Diagram AtomRule)
open R5TranslateRows (Decoder children)
open R5TranslateImp (runs)
open R5UpperChecker (checker)
open Truth

abbrev Fuel (P : Machine.Parts checker) := R5TruthArithmetic.fuel P

def runAt (P : Machine.Parts checker) (k : N L) (x y : Obj V) :=
  ∃ i j : N L, i.val=x ∧ j.val=y ∧ runs (Fuel P) k i j

def dom (F : R5UpperTruth.Frame L) (s : Bool) := if s then F.B.D.val else L.H.natural

variable (A : AtomRule (inL V))
/-- 约束本图实际产生的原子。两个槽可相等。 -/
def AtomAt (k : N L) (test : Obj V → Obj V → Prop) :=
  ∀ {n i j f v x y}, A.read n k.val i j f → Mem (inL V) v F.d → Sub (inL V) J.v v →
    Graph.OnDomain (inL V) v n → Graph.Entry (inL V) v i x → Graph.Entry (inL V) v j y →
    (Graph.Entry (inL V) F.t f v ↔ test x y)

structure Tags : Prop where
  gate : ∀ s : Bool, AtomAt J A (num R (if s then 1 else 0)) (fun x _ => Mem (inL V) x (dom F s))
  mem : AtomAt J A (num R 3) (Mem (inL V))

variable {R J A} {Q : Diagram R A} {Y : Obj V}

def Reads (J : F.Context G) (Q : Diagram R A) (p : N L) (test : Env L → Prop) :=
  ∀ {b l e n σ ρ v f}, State R J b l e p n σ ρ v → Q.I (out R e p) n.val σ f →
    (Graph.Entry (inL V) F.t f v ↔ test ρ)

variable {p q x y k : N L} {a c : Env L → Prop} (D : Decoder R Q.d Y Q.I)

theorem read_rel {n f : Obj V} {σ : Env L} (i : Q.I (Rel R k x y) n σ f) :
    A.read n k.val (σ false x) (σ false y) f := by
  obtain ⟨_,_,_,u,r⟩ := i
  simpa only [R5TranslateVerified.Rel,R.left_pair,R.right_pair] using Q.rel u r (R.left_pair _ _)


theorem eqn : Reads J Q (Eqn R x y) (fun ρ => ρ false x = ρ false y) := by
  intro b l e n σ ρ v f z i
  have h := z.toCall.node
  simp [Node,Eqn,R5TranslateVerified.Rel,Con,neg,R.left_pair,R.right_pair,(digits R).eq_iff] at h
  obtain ⟨_,_,m,r,_,o⟩ := h
  erw [o] at i
  obtain ⟨_,t,u⟩ := Q.layout.atom false i (R.left_pair _ _)
  simp only [R.left_pair,R.right_pair] at u
  exact (node_iff L.H.innerCore F.row t (Q.layout.well i) z.mv ((fits_iff F.row z.mv).mpr z.len)).trans
    (atom_iff false u z.len (z.track false x m) (z.track false y r))

theorem rel {P : Machine.Parts checker} (atom : AtomAt J A (mark R k) (runAt P k)) :
    Reads J Q (Rel R k x y) (fun ρ => runAt P k (ρ false x) (ρ false y)) := by
  intro b l e n σ ρ v f z i
  have h := z.toCall.node
  simp [Node,Eqn,R5TranslateVerified.Rel,Con,neg,R.left_pair,R.right_pair,(digits R).eq_iff] at h
  obtain ⟨_,_,m,r,_,o⟩ := h
  erw [o] at i
  exact atom (read_rel i) z.mv z.sub z.len (z.track false x m) (z.track false y r)

def member (R : RawModel (E L)) (x y : N L) := R.pair (num R 2) (R.pair x y)

theorem mem (tags : Tags R J A) :
    Reads J Q (member R x y) (fun ρ => Mem (inL V) (ρ false x) (ρ true y)) := by
  unfold member
  intro b l e n σ ρ v f z i
  have h := z.toCall.node
  simp [Node,Eqn,R5TranslateVerified.Rel,Con,neg,R.left_pair,R.right_pair,(digits R).eq_iff] at h
  obtain ⟨_,_,m,r,_,o⟩ := h
  erw [o] at i
  exact tags.mem (read_rel i) z.mv z.sub z.len (z.track false x m) (z.track true y r)

include D

theorem nt (r : Reads J Q p a) : Reads J Q (neg R p) (fun ρ => ¬ a ρ) := by
  intro b l e n σ ρ v f z i
  have h := z.toCall.node
  simp [Node,Eqn,R5TranslateVerified.Rel,Con,neg,R.left_pair,R.right_pair,(digits R).eq_iff] at h
  obtain ⟨_,s,d,_,o⟩ := h
  have u := (children z.tree).1 (R.left_pair _ _)
  rw [neg,R.right_pair] at u
  erw [o] at i
  obtain ⟨g,t,j⟩ := D.neg i
  exact (node_iff L.H.innerCore F.row t (D.well i) z.mv ((fits_iff F.row z.mv).mpr z.len)).trans
    (not_congr (r (z.down u s d.ge) j))

theorem both (r : Reads J Q p a) (u : Reads J Q q c) :
    Reads J Q (Con R p q) (fun ρ => a ρ ∧ c ρ) := by
  intro b l e n σ ρ v f z i
  have h := z.toCall.node
  simp [Node,Eqn,R5TranslateVerified.Rel,Con,neg,R.left_pair,R.right_pair,(digits R).eq_iff] at h
  obtain ⟨_,s,t,d,_,o⟩ := h
  have j := (children z.tree).2.1 (R.left_pair _ _)
  simp only [Con,R.left_pair,R.right_pair] at j
  erw [o] at i
  obtain ⟨_,_,_,w,m,g,k⟩ := D.and i
  exact (node_iff L.H.innerCore F.row w (D.well i) z.mv ((fits_iff F.row z.mv).mpr z.len)).trans
    ((conj_iff m).trans (and_congr (r (z.down j.1 s (max_bounds d).1) g)
      (u (z.down j.2 t (max_bounds d).2) k)))

omit D in
theorem quant_data {s : Bool} {b l e : N L}
    (z : Call R b l e (ex R (R5TranslateRows.tag s) x p)) :
    Child R (ex R (R5TranslateRows.tag s) x p) p ∧ Quant R s b l e (ex R (R5TranslateRows.tag s) x p) x p := by
  constructor
  · have j := (children z.tree).2.2 (by cases s; exact .inl (R.left_pair _ _); exact .inr (R.left_pair _ _))
    simpa only [ex,R.right_pair] using j
  have h := z.node
  cases s <;> simp [Node,R5TranslateRows.tag,ex,R.left_pair,R.right_pair,(digits R).eq_iff] at h
  · exact h.2.2
  exact h.2.2

theorem bind (tags : Tags R J A) (s : Bool) (r : Reads J Q p a) :
    Reads J Q (ex R (R5TranslateRows.tag s) x p)
      (fun ρ => ∃ y, Mem (inL V) y (dom F s) ∧ a (push ρ s x y)) := by
  intro b l e n σ ρ v f z i
  let H := L.H.innerCore
  obtain ⟨child,d⟩ := quant_data z.toCall
  rw [d.2.2.2.2] at i
  obtain ⟨g,t,j⟩ := D.neg i
  obtain ⟨u,k,y,w,tg,te,sn,tn⟩ := D.gen false j
  obtain ⟨h,c,ih,ic,im⟩ := D.imp k
  obtain ⟨m,cm,ib⟩ := D.neg ic
  have step {q o : Obj V} (mo : Mem (inL V) o F.d) (ap : Val.Append (inL V) v q o) :
      Graph.Entry (inL V) F.t u o ↔ (Mem (inL V) q (dom F s) → ¬ a (push ρ s x q)) := by
    have b' := z.bind child d mo ap
    have gate := read_rel ih
    simp only [push,and_self,↓reduceIte] at gate
    have fit := (fits_iff F.row mo).mpr b'.len
    have val := (ap.kp_entry H z.len).mpr (.inr ⟨rfl,rfl⟩)
    have eg := tags.gate s gate mo b'.sub b'.len val val
    exact (imp_iff H F.row im (D.well ih) (D.well ic) mo fit).trans (imp_congr eg
      ((node_iff H F.row cm (D.well ic) mo fit).trans (not_congr (r b' ib))))
  have fit := (fits_iff F.row z.mv).mpr z.len
  have exy : R5TruthLogic.Ex (inL V) n.val (R.S n).val none y w := ⟨sn,w,te,rfl⟩
  have ww := Parse.kp_well_not H (D.well k).root.1 tn (D.well k)
  rw [node_iff H F.row t (D.well i) z.mv fit]
  change (¬Graph.Entry (inL V) F.t g v) ↔ _
  rw [node_iff H F.row tg (D.well j) z.mv fit]
  change (¬¬Graph.Entry (inL V) F.t y v) ↔ _
  rw [not_not,exy.eval H F.row ww z.mv z.len]
  constructor
  · rintro ⟨q,o,_,mo,ap,_,w'⟩
    have bad : ¬ Graph.Entry (inL V) F.t u o := R5AdmissibleSemantics.at_node H F.row tn w'
    rw [step mo ap,Classical.not_imp,not_not] at bad
    exact ⟨q,bad⟩
  rintro ⟨q,mq,tq⟩
  have ma : Mem (inL V) q F.c := by
    unfold dom at mq
    split at mq
    · exact F.trans _ (F.inside F.B.D) _ mq
    exact F.trans _ (F.inside L.numObj) _ mq
  obtain ⟨o,mo,ap⟩ := F.row.1.2.2 _ z.mv _ ma
  have fit' := (fits_iff F.row mo).mpr (kp_push_length H F.row mo z.len sn ap)
  exact ⟨q,o,ma,mo,ap,trivial,(node_iff H F.row tn ww mo fit').mpr
    (fun h => (step mo ap).mp h mq tq)⟩

theorem closed {f : Obj V} {n : N L} {σ : Env L} (r : Reads J Q p a)
    (all : ∀ ρ, a ρ) (link : Linked R p q) (i : Q.I q n.val σ f) :
    TrueLine (inL V) F.c F.d F.t J.v n.val f := by
  intro v mv sv fit
  obtain ⟨_,tree,span,forest,addr,_,_,rfl⟩ := link
  obtain ⟨g,t,ig,it,im⟩ := D.imp i
  have points (s j) : ∃ y, Graph.Entry (inL V) v
      (σ false (dst R s (startAt R (dep R p)) j)) y := by
    obtain ⟨y,_,u⟩ := fit.1 _ (Q.layout.slots i _ _)
    exact ⟨y,u⟩
  choose ρ val using points
  apply (imp_iff L.H.innerCore F.row im (D.well ig) (D.well it) mv fit).mpr
  intro _
  refine (r ⟨⟨tree,grow R _,span,forest⟩,?_,fun s j _ => val s j,mv,sv,(fits_iff F.row mv).mp fit⟩ it).mpr (all ρ)
  intro s j l
  cases s
  · exact above R addr j l
  rw [(addr.2 j l).2.1]; exact (above R addr j l).trans (grow R _)
end
end R5TranslateNumber
