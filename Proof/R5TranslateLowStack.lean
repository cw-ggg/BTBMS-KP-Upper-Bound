import R5TranslateVerifiedLift
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5TranslateLow
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R5UpperChecker R5UpperKB.Machine
open R5UpperTranslation R5TranslateVerified Encodable Denumerable
open Raw (PR PRPred Func)
open GapStudy GapStudy.ThreeSort
noncomputable section
variable {α : Type} [LinearOrder α] [Zero α] {W : ℕ → α → α → Prop} (R : RawModel W)
local notation "M" => RawModel.standardModel
variable {a b c d f g : Func}

def input (z : ℕ) := ofNat Stacks (tag z)
def slotAt (j : ℕ) (e : Stacks) := addr e.1 j (if j=0 then e.2.1 else if j=1 then e.2.2.1 else e.2.2.2)
def atP (j : ℕ) : Prog (fun z => slotAt j (input z) (val z)) := by
  have h := (Primrec.ofNat Stacks).comp pr_tag
  apply build
  unfold slotAt input
  have g := Primrec.snd.comp h
  have t := Primrec.snd.comp g
  by_cases a : j=0
  · simp only [if_pos a]; exact addr_pr (Primrec.fst.comp h) (Primrec.const j) (Primrec.fst.comp g) pr_val
  by_cases b : j=1
  · simp only [if_neg a,if_pos b]; exact addr_pr (Primrec.fst.comp h) (Primrec.const j) (Primrec.fst.comp t) pr_val
  simp only [if_neg a,if_neg b]; exact addr_pr (Primrec.fst.comp h) (Primrec.const j) (Primrec.snd.comp t) pr_val

def beginP : Prog (fun d => encode (start d)) :=
  build (Primrec.encode.comp (Primrec.id.pair (Primrec.const ([],[],[]))))

def pushP (j : ℕ) : Prog (fun z => encode (R5UpperChecker.push (input z) j (val z))) :=
  build (Primrec.encode.comp (push_pr ((Primrec.ofNat Stacks).comp pr_tag) (Primrec.const j) pr_val))

def outP : Prog (fun z => formulaCode (trans (read (val z)) (input z))) :=
  build (pr_code.comp (pr_trans.comp (((Primrec.ofNat Stacks).comp pr_tag).pair (pr_read.comp pr_val))))

def spanP : Prog (fun z => span (read z)) := build (pr_span.comp pr_read)

noncomputable def limit : Formula → Stacks → ℕ
  | .neg p,e => max (encode e) (limit p e)
  | .and p q,e => max (encode e) (max (limit p e) (limit q e))
  | .ex _ p,e => max (encode e) (limit p (R5UpperChecker.push e 0 (height p+2)))
  | .exSet i p,e => max (encode e) (limit p (R5UpperChecker.push e (if i=0 then 1 else 2) (height p+2)))
  | _,e => encode e

theorem pr_limit : Primrec (fun z : Stacks × Formula => limit z.2 z.1) := by
  apply fold _ (fun z => (if op z.2 < 5 then z.1 else
      R5UpperChecker.push z.1 (sortNo z.2) (height (right z.2)+2),z.1))
    (fun z => max (encode z.1.1) (max (z.2.getD 0 0) (z.2.getD 1 0)))
  · simp only [op,right,snd,arg]
    apply Primrec.pair
    · apply Primrec.ite <;> repeat' pr_t
    exact Primrec.fst
  · exact Primrec.nat_max.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.nat_max.comp (pr_get 0 Primrec.snd (Primrec.const 0)) (pr_get 0 Primrec.snd (Primrec.const 1)))
  intro e p
  cases p <;> simp [calls,op,left,right,inside,fst,snd,arg,formulaCode,tag,val,read_code,limit,sortNo]

def limitP : Prog (fun z => limit (read (val z)) (input z)) :=
  build (pr_limit.comp (((Primrec.ofNat Stacks).comp pr_tag).pair (pr_read.comp pr_val)))

def dest (j : ℕ) (e i : α) := (atP j).val R (R.pair e i)
def init (d : α) := beginP.val R d
def bind (j : ℕ) (e x : α) := (pushP j).val R (R.pair e x)
def code (e p : α) := outP.val R (R.pair e p)
def width (p : α) := spanP.val R p
def roof (e p : α) := limitP.val R (R.pair e p)
def Fits (l e p : α) := e < l ∧ roof R e p < l

theorem pr_dest (k : ℕ) (u : PR a) (v : PR b) : PR (fun r z => dest r k (a r z) (b r z)) :=
  (atP k).pr.comp (u.pair v)
theorem pr_code' (u : PR a) (v : PR b) : PR (fun r z => code r (a r z) (b r z)) :=
  outP.pr.comp (u.pair v)
theorem pr_bind (k : ℕ) (u : PR a) (v : PR b) : PR (fun r z => bind r k (a r z) (b r z)) :=
  (pushP k).pr.comp (u.pair v)
theorem pr_fits (u : PR a) (v : PR b) (w : PR c) : PRPred (fun r z => Fits r (a r z) (b r z) (c r z)) :=
  (v.lt u).and ((limitP.pr.comp (v.pair w)).lt u)
macro "low_std" : tactic => `(tactic| (rw [Prog.std]; simp only [T.pair_std,input,tag,val,Nat.unpair_pair,ofNat_encode,read_code]))

@[simp] theorem init_std (x : ℕ) : init M x = encode (start x) := beginP.std x
@[simp] theorem bind_std (j : ℕ) (e : Stacks) (x : ℕ) : bind M j (encode e) x = encode (R5UpperChecker.push e j x) := by
  unfold bind; low_std
@[simp] theorem code_std (e : Stacks) (p : Formula) : code M (encode e) (formulaCode p) = formulaCode (trans p e) := by
  unfold code; low_std
@[simp] theorem width_std (p : Formula) : width M (formulaCode p) = span p := by rw [width,Prog.std,read_code]
@[simp] theorem roof_std (e : Stacks) (p : Formula) : roof M (encode e) (formulaCode p) = limit p e := by
  unfold roof; low_std
@[simp] theorem fits_std (l : ℕ) (e : Stacks) (p : Formula) : Fits M l (encode e) (formulaCode p) ↔ limit p e < l := by
  have a : encode e ≤ limit p e := by cases p <;> simp [limit]
  rw [Fits,roof_std]; exact and_iff_right_of_imp (a.trans_lt ·)

@[simp] theorem dest_std (j : ℕ) (e : Stacks) (x : ℕ) : dest M j (encode e) x = slotAt j e x := by
  unfold dest; low_std

def Update (j : ℕ) (n e v : α) :=
  let t := bind R j e v
  let same := fun k => ∀ i, i < n → dest R k t i = dest R k e i
  let up := fun k => dest R k t R.zero = v ∧ ∀ i, i < n → dest R k t (R.S i) = dest R k e i
  (if j=0 then up 0 else same 0) ∧ (if j=1 then up 1 else same 1) ∧ (if j=2 then up 2 else same 2)

theorem pr_update (j : ℕ) (u : PR a) (h : PR b) (w : PR c) :
    PRPred (fun r z => Update r j (a r z) (b r z) (c r z)) := by
  have t := pr_bind j h w
  have check (k : ℕ) : PRPred (fun r z =>
      let x := bind r j (b r z) (c r z)
      if j=k then dest r k x r.zero = c r z ∧ ∀ i, i < a r z → dest r k x (r.S i) = dest r k (b r z) i
      else ∀ i, i < a r z → dest r k x i = dest r k (b r z) i) := by
    have rhs := pr_dest k (h.comp PR.id.left) PR.id.right
    have lhs := t.comp PR.id.left
    by_cases m : j=k
    · simp only [if_pos m]
      refine ((pr_dest k t PR.zero).eq w).and ((((pr_dest k lhs PR.id.right.succ).eq rhs).allBound u).of_iff ?_)
      intro N l z W r i
      simp only [r.left_pair,r.right_pair]
    simp only [if_neg m]
    refine (((pr_dest k lhs PR.id.right).eq rhs).allBound u).of_iff ?_
    intro N l z W r i
    simp only [r.left_pair,r.right_pair]
  exact (check 0).and ((check 1).and (check 2))

theorem update_std (j : ℕ) (m : j≤2) (n : ℕ) (e : Stacks) (v : ℕ) : Update M j n (encode e) v := by
  have : j=0 ∨ j=1 ∨ j=2 := by omega
  simp only [Update,bind_std,dest_std]
  rcases this with rfl|rfl|rfl <;> simp [slotAt,R5UpperChecker.push,T.succ_std,cons,show (M).zero = 0 from rfl]
end
end R5TranslateLow
