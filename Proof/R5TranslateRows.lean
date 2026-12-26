import R5TranslateRowsJoin

/-! 原受检头的末式先在多一槽的元数译码，收回该槽，再接当前前缀专用的蕴涵。
    正确性只在本次 Context 中使用。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5TranslateRows
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse
open OneY.PairPTO.ACA R5AdmissibleModel R5UpperKB R5UpperTranslation R5AdmissibleSemantics
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    {F : R5UpperTruth.Frame L} {G : L.M} (J : F.Context G)

def arity : N L := ⟨J.n,J.fin _ L.H.same_numbers.1⟩

def initial : Env L := fun _ _ => J.n

variable [LinearOrder (N L)] [_root_.Zero (N L)] (R : RawModel (E L)) (h : N L)

def width := R.S (arity J)

theorem initial_mem (s : Bool) (x : N L) : Mem (inL V) (initial J s x) (width J R).val :=
  (succ R (arity J) _).mpr (.inr rfl)

def FinalLeaves (extra : Obj V → Obj V → Prop) (t n f : Obj V) :=
  extra n f ∨ R5TruthLogic.Law (inL V) n f ∨ (n = J.n ∧ f = t)

/-- 全部输入均与当前头和前缀同域。`extra` 可依赖当前边图与前缀。 -/
structure Inputs (extra : Obj V → Obj V → Prop) (d D : Obj V) (I : Image L)
    (σ : Env L) (q : Obj V) : Prop where
  decoder : Decoder R d D I
  shifts : Shifts R h I
  expand : Expand R h (cap R h (width J R)) I
  leaves : Axioms R h (cap R h (width J R)) I (fun n f => J.Leaf n f ∨ extra n f)
  last : I (lastProg.val R (R.right h)) (width J R).val σ q

variable {J R h} {extra : Obj V → Obj V → Prop} {d T q f : Obj V} {I : Image L} {σ : Env L}

/-- 完全句法的构造。`FinalLeaves` 只为所造的蕴涵开放一个指定的 (元数,公式) 对。 -/
theorem assemble (ok : Check R h) (u : Inputs J R h extra d T I σ q) (wf : Well (inL V) f J.n) :
    ∃ g t, ∃ P Q S Z : Tape (Obj V),
      Gen (inL V) J.n g (width J R).val q ∧ Imp (inL V) J.n t g f ∧
      Adds (inL V) L.H.natural P Q J.n g ∧ Adds (inL V) L.H.natural Q S J.n t ∧
      Adds (inL V) L.H.natural S Z J.n f ∧
      Z.Checked (inL V) L.H.natural (fun n b => J.Leaf n b ∨ FinalLeaves J extra t n b) ∧
      Z.At (inL V) L.H.natural S.length J.n f := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨P,k,len,last,s⟩ := place ok u.decoder u.shifts u.expand u.leaves u.last
  have c := checked R h P _ ok len s
  obtain ⟨g,gen⟩ := make_gen L.H.innerCore (succ R (arity J)) q
  obtain ⟨t,im⟩ := R5TruthScheme.make_imp L.H.innerCore J.n g f
  have c' : P.Checked (inL V) L.H.natural (fun n b => J.Leaf n b ∨ FinalLeaves J extra t n b) := by
    apply change_leaves c
    rintro n b ((l|e)|law)
    · exact .inl l
    · exact .inr (.inl e)
    exact .inr (.inr (.inl law))
  obtain ⟨Q,S,Z,a,b,y,e,z⟩ := join L.H.innerCore c' last wf gen im
    (.inr (.inr (.inr ⟨rfl,rfl⟩)))
  exact ⟨g,t,P,Q,S,Z,gen,im,a,b,y,e,z⟩

/-- 只要求同一 J 上从原全称译本到实际末句的赋值蕴涵。 -/
def Local (K : F.Context G) (m p b : Obj V) := ∀ g, Gen (inL V) K.n g m p →
  ∀ v, Mem (inL V) v F.d → Sub (inL V) K.v v → R5AdmissibleSemantics.Fits (inL V) F.c v K.n →
    Entry F.t g v → Entry F.t b v

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem local_leaf {m g t : Obj V} (wq : Well (inL V) q m) (wf : Well (inL V) f J.n)
    (bridge : Local J m q f) (gn : Gen (inL V) J.n g m q) (im : Imp (inL V) J.n t g f) :
    TrueLine (inL V) F.c F.d F.t J.v J.n t := by
  intro v mv sv lv
  have wg := gen_well L.H.innerCore gn J.fin wq
  exact (imp_iff L.H.innerCore F.row im wg wf mv lv).mpr (bridge g gn v mv sv lv)

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem same_prefix {v : Obj V} (sub : Sub (inL V) J.v v)
    (len : Graph.OnDomain (inL V) v J.n) : v = J.v := by
  apply L.H.innerCore.ext
  intro z
  refine ⟨?_,sub z⟩
  intro mz
  obtain ⟨i,x,mi,a⟩ := len.1 z mz
  obtain ⟨y,⟨b,mb,p⟩,_⟩ := J.len.2 i mi
  obtain rfl := len.single (show Entry v i x from ⟨z,mz,a⟩)
    (sub.move (show Entry J.v i y from ⟨b,mb,p⟩))
  exact (L.H.innerCore.same_pair a p).symm ▸ mb

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
/-- 可直接选定一个见证（例如空集）。只需旧赋值追加该值后，原译本真推出末句真。 -/
theorem one_value {m x w : Obj V} (wq : Well (inL V) q m) (mx : Mem (inL V) x F.c)
    (mw : Mem (inL V) w F.d) (ap : Val.Append (inL V) J.v x w)
    (read : Entry F.t q w → Entry F.t f J.v) : Local J m q f := by
  rintro g ⟨y,z,k,l,s,r⟩ v mv sv len e
  obtain rfl := (same_prefix sv ((fits_iff F.row mv).mp len)).symm
  have a : R5TruthLogic.All (inL V) J.n m none g q := ⟨y,z,k,⟨s,z,l,rfl⟩,r⟩
  exact read (a.use L.H.innerCore F.row wq J.mv J.len mx mw ap trivial e)

def ValidAt (K : F.Context G) (A : Obj V → Obj V → Prop) := ∀ n b, A n b →
  Well (inL V) b n → TrueLine (inL V) F.c F.d F.t K.v n b

theorem reject (ok : Check R h) (u : Inputs J R h extra d T I σ q) (valid : ValidAt J extra)
    (last : J.End f) (wf : Well (inL V) f J.n) (bridge : Local J (width J R).val q f) :
    ¬∃ X, Mem (inL V) X F.B.D.val ∧ J.Describes X := by
  letI : Nonempty (Obj V) := ⟨L.H.natural⟩
  obtain ⟨g,t,_,_,_,_,gn,im,_,_,_,checked',atEnd⟩ := assemble ok u wf
  apply J.reject checked' _ atEnd last
  rintro n b (a|law|⟨rfl,rfl⟩) wb
  · exact valid _ _ a wb
  · exact R5TruthLogic.law_sound L.H.innerCore F.row law
  exact local_leaf (u.decoder.well u.last) wf bridge gn im

/-- 可由原头或加强头调用。`read` 只需把该头的实际接受证书还原为原 Check。
    `data` 在同一 h、R、F、G、J 下给出局部证书，不量化无关前缀。 -/
theorem heads {c : R5AdmissibleRoot.Checker} (B : Machine.Parts c)
    (read : ∀ {X : Type} [Nonempty X] {W : Relation X} (A : Layer W)
      [LinearOrder (N A)] [_root_.Zero (N A)] (r : RawModel (E A)) (j : N A),
      Accepted A B j → Check r j)
    (data : ∀ {X : Type} [Nonempty X] {W : Relation X} (A : Layer W), A.ActualScene →
      ∀ (j : N A), Accepted A B j → ∀ [LinearOrder (N A)] [_root_.Zero (N A)]
      (r : RawModel (E A)) (s v w : Obj W), GraphOf A (slot r j) s →
        GraphOf A (cells r j) v → GraphOf A (stmt r j) w → Check r j →
      ∀ (F' : R5UpperTruth.Frame A) (G' : A.M),
        (∀ y x : N A, Entry G'.val y.val x.val ↔ ∃ t, Record A B j y x t) →
      ∀ (K : F'.Context G') (b : Obj W), K.End b → Well (inL W) b K.n →
        ∃ a d T I σ p, Inputs K r j a d T I σ p ∧ ValidAt K a ∧ Local K (width K r).val p b) :
    HeadSound B := by
  intro X _ W A scene j acc
  obtain ⟨ord,z,⟨r⟩⟩ := model A
  have ok := read A r j acc
  obtain ⟨s,v,w,sl,cl,st⟩ := graphs A r j
  obtain ⟨F'⟩ := R5UpperTruth.frame A
  obtain ⟨G',eq⟩ := graph_record B A F' j
  obtain ⟨K⟩ := F'.context G'
  obtain ⟨b,last,wf⟩ := K.has_end
  obtain ⟨_,_,_,_,_,_,u,valid,bridge⟩ := data A scene j acc r s v w sl cl st ok F' G' eq K b last wf
  rintro ⟨_,a,path⟩
  exact reject ok u valid last wf bridge (K.trace_of_path a path (fun y x => (eq y x).mpr))

end
end R5TranslateRows
