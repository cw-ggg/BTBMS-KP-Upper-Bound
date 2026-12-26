import R5TranslateVerifiedTerm

/-! 栈环境和可计算的递归调用界。只以标准计算证明新检验不会删掉原证明。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5TranslateVerified
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperChecker R5UpperKB.Machine
open R5UpperTranslation Encodable Denumerable
open Raw (PR PRPred Func)
open Nat.Partrec (Code)
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
abbrev Context := Vars × Stacks

def bind (s : Bool) (e : Context) (x v : ℕ) : Context :=
  if s then ((e.1.1,x::e.1.2),push e.2 1 v) else ((x::e.1.1,e.1.2),push e.2 0 v)

def empty (d : ℕ) : Context := (([],[]),start d)

def raw (e : Context) (p : Formula) := embed p (idx e.1.1) (idx e.1.2)

def body (e : Context) (p : Formula) := Tagged.lowCode (raw e p) (slots e.2)

theorem depth_eq (p : Formula) (n m : ℕ → ℕ) : Tagged.lowDepth (embed p n m) = height p := by
  induction p generalizing n m <;> simp [height,Tagged.lowDepth,embed, *]

theorem pr_bind (s : Bool) : Primrec (fun z : Context × ℕ × ℕ => bind s z.1 z.2.1 z.2.2) := by
  cases s <;> simp [bind] <;> repeat' first | with_reducible apply push_pr | prc

def inCtx (z : ℕ) := ofNat Context (tag z)
def src (z : ℕ) := read (val z)

def extendP (s : Bool) : Prog (fun z => encode (bind s (inCtx z) (tag (val z)) (val (val z)))) := by
  apply build
  exact Primrec.encode.comp ((pr_bind s).comp (((Primrec.ofNat Context).comp pr_tag).pair
    ((pr_tag.comp pr_val).pair (pr_val.comp pr_val))))

def heightP : Prog (fun k => height (read k)) := build (pr_height.comp pr_read)

theorem pr_raw : Primrec (fun z => put (raw (inCtx z) (src z))) :=
  pr_embed.comp ((Primrec.fst.comp ((Primrec.ofNat Context).comp pr_tag)).pair (pr_read.comp pr_val))

def widthP : Prog (fun z => Tagged.lowWidth (raw (inCtx z) (src z))) :=
  build ((pr_span.comp pr_raw).of_eq fun _ => span_put _)

def bodyP : Prog (fun z => formulaCode (body (inCtx z) (src z))) :=
  build (pr_code.comp ((pr_trans.comp ((Primrec.snd.comp ((Primrec.ofNat Context).comp pr_tag)).pair
    pr_raw)).of_eq fun _ => trans_put _ _))

def level (s : Bool) (e : Context) (x : ℕ) := if s then idx e.1.2 x else idx e.1.1 x

def dest (s : Bool) (e : Context) (x : ℕ) :=
  if s then (slots e.2).r (level s e x) else (slots e.2).n (level s e x)

theorem pr_level (s : Bool) : Primrec (fun z : Context × ℕ => level s z.1 z.2) := by
  cases s <;> simp [level] <;> apply pr_idx.comp <;> repeat' prc

def levelP (s : Bool) : Prog (fun z => level s (inCtx z) (val z)) :=
  build ((pr_level s).comp (((Primrec.ofNat Context).comp pr_tag).pair pr_val))

theorem pr_dest (s : Bool) : Primrec (fun z : Context × ℕ => dest s z.1 z.2) := by
    cases s <;> simp only [dest,Bool.false_eq_true,↓reduceIte,slots]
    · exact addr_pr (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 0)
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) (pr_level false)
    exact addr_pr (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const 1)
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) (pr_level true)
def destP (s : Bool) : Prog (fun z => dest s (inCtx z) (val z)) := by
  have v : Primrec (fun z => (inCtx z,val z)) := ((Primrec.ofNat Context).comp pr_tag).pair pr_val
  apply build
  exact ((pr_dest s).comp v).of_eq (fun _ => rfl)

noncomputable def ceiling : Formula → Context → ℕ
  | .neg p,e => max (encode e) (ceiling p e)
  | .and p q,e => max (encode e) (max (ceiling p e) (ceiling q e))
  | .ex x p,e => max (encode e) (ceiling p (bind false e x (height p+2)))
  | .exSet x p,e => max (encode e) (ceiling p (bind true e x (height p+2)))
  | _,e => encode e

theorem le_ceiling (e : Context) (p : Formula) : encode e ≤ ceiling p e := by
  cases p <;> simp [ceiling]

theorem pr_ceiling : Primrec (fun z : Context × Formula => ceiling z.2 z.1) := by
  apply fold _ (fun z => (if op z.2 = 5 then bind false z.1 (fst z.2) (height (right z.2)+2)
    else if op z.2 = 6 then bind true z.1 (fst z.2) (height (right z.2)+2) else z.1,z.1))
    (fun z => max (encode z.1.1) (max (z.2.getD 0 0) (z.2.getD 1 0)))
  · have a : Primrec (fun z : Context × Formula => (z.1,fst z.2,height (right z.2)+2)) := by
      simp only [fst,arg,right,snd]; repeat' first | with_reducible apply pr_height.comp | prc
    have t : Primrec (fun z : Context × Formula => op z.2) := pr_tag.comp (pr_code.comp Primrec.snd)
    exact (Primrec.ite (Primrec.eq.comp t (Primrec.const 5)) ((pr_bind false).comp a)
      (Primrec.ite (Primrec.eq.comp t (Primrec.const 6)) ((pr_bind true).comp a) Primrec.fst)).pair Primrec.fst
  · exact Primrec.nat_max.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.nat_max.comp (pr_get 0 Primrec.snd (Primrec.const 0)) (pr_get 0 Primrec.snd (Primrec.const 1)))
  intro e p
  cases p <;> simp [calls,op,left,right,inside,fst,snd,arg,formulaCode,tag,val,read_code,ceiling]

def capP : Prog (fun z => ceiling (src z) (inCtx z)) :=
  build (pr_ceiling.comp (((Primrec.ofNat Context).comp pr_tag).pair (pr_read.comp pr_val)))

def dep (p : α) := heightP.val R p
def cap (e p : α) := capP.val R (R.pair e p)
def wid (e p : α) := widthP.val R (R.pair e p)
def out (e p : α) := bodyP.val R (R.pair e p)
def lev (s : Bool) (e i : α) := (levelP s).val R (R.pair e i)
def dst (s : Bool) (e i : α) := (destP s).val R (R.pair e i)
def ext (s : Bool) (e x v : α) := (extendP s).val R (R.pair e (R.pair x v))

macro "std_env" : tactic => `(tactic| ((first | unfold dep | unfold cap | unfold wid | unfold out | unfold lev | unfold dst | unfold ext); rw [Prog.std] <;> simp only [T.pair_std,
  inCtx,src,tag,val,Nat.unpair_pair,ofNat_encode,read_code]))

@[simp] theorem dep_std (p : Formula) : dep M (formulaCode p) = height p := by std_env
@[simp] theorem cap_std (e : Context) (p : Formula) : cap M (encode e) (formulaCode p) = ceiling p e := by std_env
@[simp] theorem wid_std (e : Context) (p : Formula) : wid M (encode e) (formulaCode p) = Tagged.lowWidth (raw e p) := by std_env
@[simp] theorem out_std (e : Context) (p : Formula) : out M (encode e) (formulaCode p) = formulaCode (body e p) := by std_env
@[simp] theorem lev_std (s : Bool) (e : Context) (i : ℕ) : lev M s (encode e) i = level s e i := by std_env
@[simp] theorem dst_std (s : Bool) (e : Context) (i : ℕ) : dst M s (encode e) i = dest s e i := by std_env
@[simp] theorem ext_std (s : Bool) (e : Context) (x v : ℕ) : ext M s (encode e) x v = encode (bind s e x v) := by std_env

end
end R5TranslateVerified
