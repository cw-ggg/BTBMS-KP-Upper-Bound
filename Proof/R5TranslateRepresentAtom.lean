import R5TranslateRepresentSpec
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5TranslateRepresent
open OneY.PairPTO.ACA R5UpperTranslation R5UpperKB R5TranslateVerified
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin Parse Truth
open R5AdmissibleModel R5AdmissibleSemantics R5TranslateLow
open R5UpperTruth (Frame MemAt memAt_iff)
open R5TranslatePool (Diagram AtomRule Maps entries)
open R5TranslateRows (Decoder succ)
open R5TranslateSymbols (ruleFor)
noncomputable section
variable {U : Type} [Nonempty U] {V : Relation U} {L : Layer V}
    [LinearOrder (N L)] [_root_.Zero (N L)] {R : RawModel (E L)}
    {F : Frame L} {G : L.M} {J : F.Context G}
    {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}
    {b i e p q x y n u o : N L} {a d t f g v w r : Obj V} {σ τ : Env L} {s : Bool}
open R5TranslatePool (names)
open R5TranslateImp (args port relation)
open R5TranslateEnd (env mark)
open R5UpperTruth (Build interpret)

variable {k l m X Y' Z : Obj V}

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem entry_read (tr : Head.Trans (inL V) a) (ma : Mem (inL V) L.H.natural a)
    (row : RowTest (inL V) a d t) (mw : Mem (inL V) w d) (lw : Graph.OnDomain (inL V) w m)
    (h : Build (inL V) m (names k l r) (Graph.entry 0 1 2) f)
    (hk : Graph.Entry (inL V) w k X) (hl : Graph.Entry (inL V) w l Y')
    (hr : Graph.Entry (inL V) w r Z) : Graph.Entry (inL V) t f w ↔ Graph.Entry (inL V) X Y' Z := by
  obtain ⟨_,fin,len,b⟩ := (row.1.1 _).mp mw
  obtain rfl := L.H.innerCore.same_length lw len
  let ρ : ℕ → Inside (inL V) a := fun j => if j=0 then ⟨_,b _ _ hk⟩ else
    if j=1 then ⟨_,b _ _ hl⟩ else ⟨_,b _ _ hr⟩
  have hρ : Truth.Match (inL V) a w (names k l r) ρ := by
    intro j
    unfold names ρ
    split_ifs <;> assumption
  exact ((interpret L.H.innerCore row h fin (fun j => lw.domain (hρ j))).2 _ mw lw ρ hρ).trans
    ((Graph.entry_real _ _ _).trans ((L.H.innerCore.passage tr ma).entry (ρ 0) (ρ 1) (ρ 2)))

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem named_read (tr : Head.Trans (inL V) a) (row : RowTest (inL V) a d t)
    (mw : Mem (inL V) w d) (lw : Graph.OnDomain (inL V) w m) {j : ℕ}
    (h : Build (inL V) m (args J.σ (j+5) l r) (relation (j+5)) f)
    (hk : Graph.Entry (inL V) w (J.σ (port j)) X)
    (hω : Graph.Entry (inL V) w (J.σ 0) L.H.natural)
    (hl : Graph.Entry (inL V) w l x.val) (hr : Graph.Entry (inL V) w r y.val) :
    Graph.Entry (inL V) t f w ↔ Graph.Entry (inL V) X x.val y.val := by
  obtain ⟨_,fin,len,b⟩ := (row.1.1 _).mp mw
  obtain rfl := L.H.innerCore.same_length lw len
  let ρ : ℕ → Inside (inL V) a
    | 0 => ⟨_,b _ _ hl⟩
    | 1 => ⟨_,b _ _ hr⟩
    | 2 => ⟨_,b _ _ hω⟩
    | _ => ⟨_,b _ _ hk⟩
  have hρ : Truth.Match (inL V) a w (args J.σ (j+5) l r) ρ := by
    rintro (_|_|_|i)
    · exact hl
    · exact hr
    · exact hω
    exact hk
  refine ((interpret L.H.innerCore row h fin (fun z => lw.domain (hρ z))).2 _ mw lw ρ hρ).trans ?_
  rw [relation,EdgeCode.Sat,Second.Formula.Real,Second.Formula.Real,Graph.entry_real]
  exact (and_iff_right (show Mem (inner (inL V) a) (ρ 0) (ρ 2) from x.property)).trans
    ((and_iff_right (show Mem (inner (inL V) a) (ρ 1) (ρ 2) from y.property)).trans
    ((L.H.innerCore.passage tr (b _ _ hω)).entry (ρ 3) (ρ 0) (ρ 1)))

structure Routes (J : F.Context G) (r : Obj V) : Prop where
  inside : ∀ a i, Graph.Entry (inL V) r a i → Mem (inL V) i J.n
  one : ∀ a i j, Graph.Entry (inL V) r a i → Graph.Entry (inL V) r a j → i=j

variable (tr : Head.Trans (inL V) a) (row : RowTest (inL V) a d t)
    (routes : Routes J r) (ok : R5TranslateSymbols.Compatible R J u o)
include tr row routes ok in
theorem program_read {l' r' l₀ r₀ : Obj V}
    (mw : Mem (inL V) w d) (lw : Graph.OnDomain (inL V) w m)
    (mv : Mem (inL V) v F.d) (lv : Graph.OnDomain (inL V) v m)
    (pw : Prefix J w) (sv : Sub (inL V) J.v v)
    (left : (ruleFor J R (entries L r) u o).read m (mark R i).val l' r' g)
    (right : (ruleFor J R (entries L r) u o).read m (mark R i).val l₀ r₀ f)
    (wx : Graph.Entry (inL V) w l' x.val) (wy : Graph.Entry (inL V) w r' y.val)
    (vx : Graph.Entry (inL V) v l₀ x.val) (vy : Graph.Entry (inL V) v r₀ y.val) :
    Graph.Entry (inL V) t g w ↔ Graph.Entry (inL V) F.t f v := by
  have ωw : Graph.Entry (inL V) w (J.σ 0) L.H.natural := pw.1 0 (by decide)
  have ωv : Graph.Entry (inL V) v (J.σ 0) L.H.natural := sv.move (domain_entry J 0 (by decide))
  have get (z) (hz : Mem (inL V) z J.n) : ∃ W B, Graph.Entry (inL V) w z W ∧
      Graph.Entry (inL V) v z B ∧ (Graph.Entry (inL V) W x.val y.val ↔ Graph.Entry (inL V) B x.val y.val) := by
    obtain ⟨B,hB,_⟩ := J.len.2 z hz
    obtain ⟨W,hW,_⟩ := lw.2 z (lv.domain (sv.move hB))
    exact ⟨W,B,hW,sv.move hB,pw.2 z hz _ _ hW hB x y⟩
  by_cases h : R5TranslateSymbols.Named (env R u o) 9 (mark R i).val
  · obtain ⟨j,_,b⟩ := h
    have eq : mark R i = env R u o j := Subtype.ext b
    by_cases small : j < 5
    · rw [R5TranslateEnd.env,if_pos small] at eq
      exact (R5TranslateImp.small_ne R small i eq.symm).elim
    obtain ⟨j,rfl⟩ : ∃ k, j=k+5 := ⟨j-5,by omega⟩
    rw [eq] at left right
    obtain ⟨_,_,hw,hv,eqv⟩ := get _ (J.slots (port j))
    exact (named_read (J:=J) (j:=j) tr row mw lw (R5TranslateSymbols.recover_atom J R _ ok left) hw ωw wx wy).trans
      (eqv.trans (named_read (J:=J) (j:=j) F.trans F.row mv lv (R5TranslateSymbols.recover_atom J R _ ok right) hv ωv vx vy).symm)
  obtain ⟨z,_,hz,_,bg⟩ := (R5TranslateSymbols.elsewhere h).mp left
  obtain ⟨z',_,hz',_,bf⟩ := (R5TranslateSymbols.elsewhere h).mp right
  obtain rfl := routes.one _ _ _ hz hz'
  obtain ⟨_,_,hw,hv,eqv⟩ := get _ (routes.inside _ _ hz)
  obtain ⟨_,_,_,b⟩ := (row.1.1 _).mp mw
  exact (entry_read tr (b _ _ ωw) row mw lw bg hw wx wy).trans
    (eqv.trans (entry_read F.trans (F.inside L.numObj) F.row mv lv bf hv vx vy).symm)
end
end R5TranslateRepresent
