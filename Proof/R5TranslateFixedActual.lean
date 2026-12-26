import R5TranslateFixedRows

/-! 只改头，逐个保留输入实现 C 的 Record。在同一实际图上构造受限投影。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5TranslateFixed
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5AdmissibleSemantics
open R5TranslateImp R5TranslateEnd
open R5TranslateSymbols (ruleFor Compatible compatible oneFor totalFor supplyFor decodeFor)
open R5TranslatePool (entries)
open R5TranslateProgram (DiagramFor I Restricts filtered)
open R5TranslateRows (Shifts Expand Decoder)
open R5TranslateNumber (Fuel Tags)
open R5UpperChecker (checker)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)
    [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L)) (C : Machine.Parts checker)
    {h : N L}

def install := { R5TranslateProgram.program with fuel := C.fuel }

theorem installed (h : N L) : Accepted L (install C) h ↔ Strict R h ∧
    R5TranslateExpand.Selected R h ∧ R5TranslateVerified.Tests R h := by
  have e : (install C).head = R5TranslateProgram.program.head := rfl
  unfold Accepted
  rw [e]
  exact R5TranslateProgram.checks R h

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem record_eq (h x y t : N L) : Record L (install C) h x y t ↔ Record L C h x y t := Iff.rfl

theorem cert_iff (x y t : N L) : Machine.Cert R (install C) h x y t ↔ Record L (install C) h x y t := by
  refine ⟨record L (install C) R,?_⟩
  have z : R.zero = (K L).zero :=
    (R5TruthArithmetic.zero_real R.zero R.zero).mp ((R.zero_graph _ _).mpr rfl)
  have s : R.S = (K L).S := funext fun i => (next L _ _).mp ((R.succ_graph i _).mpr rfl)
  have b (i : N L) : i < (K L).S i := by rw [← s,R.s]; exact R.M.lt_next _
  have grow {a : N L} {p : N L → Prop} (m : ∃i, a=(K L).S i ∧ p i) :
      ∃i, i<a ∧ a=(K L).S i ∧ p i := by
    obtain ⟨i,rfl,u⟩ := m
    exact ⟨i,b i,rfl,u⟩
  simp only [Machine.Cert,Machine.Dom,Machine.Yes,(proj L R).1,(proj L R).2,pair_eq L R,z,s]
  exact fun v => ⟨v.1.imp_right grow,v.2.1.imp_right grow,v.2.2⟩

structure Placed (h b : N L) (r : Obj V) (flag : Bool) (d : N L)
    (Q : DiagramFor J R (entries L r) h d) (T S q : Obj V) : Prop where
  accepted : Accepted L (install C) h
  edges : Edges (install C) h G
  graphs : Graphs J (tests (Fuel C) d (R.right (R.right h)))
  view : View J R C h b Q T
  restrict : Restricts J Q T S
  decode : Decoder R Q.d S (I J Q)
  last : Copy R J h Q.d S (I J Q) (Atom J) flag d q
  shifts : Shifts R h (I J Q)
  expand : ∀ u, Expand R h u (I J Q)

theorem place (sp : Spec R C) (ok : Accepted L (install C) h) (eg : Edges (install C) h G)
    (extra : N L) : ∃ K : F.Context G, Sub (inL V) J.v K.v ∧ ∃ b r, extra < b ∧
      ∃ flag d, ∃ Q : DiagramFor K R (entries L r) h d, ∃ T S q, Placed K R C h b r flag d Q T S q := by
  obtain ⟨check,sel,ts⟩ := (installed R C h).mp ok
  obtain ⟨flag,d,m,code⟩ := split_head R check
  obtain ⟨W,s,_,_,_,_,b,r,v,c,u,p⟩ := allocate J R C h extra
  obtain ⟨K,z,_,_,_,_,g,w⟩ := prepare (Fuel C) d (R.right (R.right h)) W
  have a := p.extend z
  obtain ⟨te,one,sup⟩ := a.rules
  have co := compatible R K (a:=Fuel C) (fun _ i => sp.agree i) w
  let A := entries L r
  obtain ⟨Q⟩ := R5TranslatePool.graph R (ruleFor K R A d (R.right (R.right h)))
  obtain ⟨T,rt⟩ := Q.project
  obtain ⟨q,cp⟩ := copy_of_code Q K check rt m code (supplyFor K R A _ _)
  have dec := decodeFor K R A one co Q rt
  obtain ⟨S,y,l,t⟩ := filtered K Q dec cp
  have tags : Tags R K (ruleFor K R A d (R.right (R.right h))) := by
    constructor
    · intro j
      cases j
      · exact catalogue_read co g 0
      exact catalogue_read co g 1
    exact catalogue_read co g 3
  refine ⟨K,fun _ j => z _ (s _ j),b,r,v,flag,d,Q,T,S,q,ok,eg,g,
    ⟨sp,u,c,?_,tags,dec,oneFor K R A one co,ts⟩,y,l,t,?_,?_⟩
  · intro k h'
    exact program_read sp co g (fun _ => a.read h')
  · exact R5TranslateShifts.of_templates Q (R5TranslateShifts.rule_templates K co te) check.1
  exact fun _ => R5TranslateExpand.expand Q (totalFor K R A sup _ _) check.1
    (R5TranslateExpand.needed_selected R sel)

theorem actual (sp : Spec R C) (F : R5UpperTruth.Frame L) (ok : Accepted L (install C) h)
    (extra : N L) : ∃ G : L.M, Edges (install C) h G ∧ (∀ x y : N L,
      Graph.Entry (inL V) G.val x.val y.val ↔ ∃ t, Machine.Cert R (install C) h x y t) ∧
    ∀ J : F.Context G, ∃ K : F.Context G, Sub (inL V) J.v K.v ∧ ∃ b r, extra<b ∧
      ∃ flag d, ∃ Q : DiagramFor K R (entries L r) h d, ∃ T S q, Placed K R C h b r flag d Q T S q := by
  obtain ⟨G,eg⟩ := graph_record (install C) L F h
  exact ⟨G,eg,fun x y => (eg x y).trans (exists_congr fun t => (cert_iff R C x y t).symm),
    fun J => place J R C sp ok eg extra⟩

variable {R J C} {b d : N L} {r T S q : Obj V} {flag : Bool}
    {Q : DiagramFor J R (entries L r) h d}

theorem Placed.at_image {i k : N L} (a : Placed J R C h b r flag d Q T S q) (l : i<R.S (top R h))
    {x y : N L} (j : R5TranslateVerified.Rel R (mark R k) x y ≤ stmt R h i)
    {n g v u w : Obj V} {σ : Env L}
    (m : I J Q (R5TranslateVerified.Rel R (mark R k) x y) n σ g)
    (mv : Mem (inL V) v F.d) (sub : Sub (inL V) J.v v) (len : Graph.OnDomain (inL V) v n)
    (h₁ : Graph.Entry (inL V) v (σ false x) u) (h₂ : Graph.Entry (inL V) v (σ false y) w) :
    Graph.Entry (inL V) F.t g v ↔ ∃s t : N L, s.val=u ∧ t.val=w ∧ ∃z, Machine.Yes R (install C) k s t z := by
  refine (a.view.covered k (a.view.within.row l j) (R5TranslateNumber.read_rel m.2) mv sub len h₁ h₂).trans ?_
  exact exists_congr fun s => exists_congr fun t => and_congr_right fun _ =>
    and_congr_right fun _ => hit R C k s t

theorem Placed.reject (p : Placed J R C h b r flag d Q T S q) (a : Remaining J R C h Q) :
    ¬∃ X, Mem (inL V) X F.B.D.val ∧ J.Describes X := by
  obtain ⟨e,w,v⟩ := p.view.leaves a
  obtain ⟨_,u,m⟩ := J.has_end
  exact R5TranslateImp.reject J R (install C) ((installed R C h).mp p.accepted).1.1 p.edges
    p.graphs p.last ⟨p.decode,p.shifts,p.expand _,w,p.last.ordinary⟩ v u m
end
end R5TranslateFixed
