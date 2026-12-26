import R5UpperCheckerLow

/-! 用三个栈编译 Tagged 的自由参数、量词和概括式。 -/
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace R5UpperChecker
open OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort
noncomputable section
abbrev Stacks := ℕ × List ℕ × List ℕ × List ℕ

def start (d : ℕ) : Stacks := (d,[],[],[])
def addr (d k : ℕ) (l : List ℕ) (i : ℕ) :=
  if i < l.length then l.getD i 0 else d+2+3*(i-l.length)+k

def slots (s : Stacks) : Tagged.Slots :=
  ⟨addr s.1 0 s.2.1,addr s.1 1 s.2.2.1,addr s.1 2 s.2.2.2⟩

def push (s : Stacks) (k i : ℕ) : Stacks :=
  if k = 0 then (s.1,i::s.2.1,s.2.2) else
  if k = 1 then (s.1,s.2.1,i::s.2.2.1,s.2.2.2) else (s.1,s.2.1,s.2.2.1,i::s.2.2.2)

@[simp] theorem init_slots (d : ℕ) : slots (start d) = Tagged.freeSlots d := by
  unfold slots start Tagged.freeSlots
  rfl

@[simp] theorem cons_addr (d k i : ℕ) (l : List ℕ) :
    addr d k (i::l) = cons (addr d k l) i := by
  funext j
  cases j <;> simp [addr,cons]

@[simp] theorem push_slots (s : Stacks) (k : Kind) (i : ℕ) :
    slots (push s (Tagged.KindIndex k) i) = (slots s).push k i := by
  cases k <;> simp [slots,push,Tagged.KindIndex,Tagged.Slots.push]

@[simp] theorem top_slots (s : Stacks) (i : ℕ) :
    slots (push s 2 i) = (slots s).top i := by
  simp [slots,push,Tagged.Slots.top]

def sortNo (p : Formula) := if op p = 5 then 0 else if fst p = 0 then 1 else 2

noncomputable def trans : Formula → Stacks → Formula
  | .eq x y,s => .eq ((slots s).n x) ((slots s).n y)
  | .rel i x y,s => if i = 0 then .rel 4 ((slots s).r x) ((slots s).f y) else
      .rel (4+i) ((slots s).n x) ((slots s).n y)
  | .mem x y,s => .rel 3 ((slots s).n x) ((slots s).r y)
  | .neg p,s => .neg (trans p s)
  | .and p q,s => .and (trans p s) (trans q s)
  | .ex _ p,s => Tagged.sortedAll 0 (height p+2) (trans p (push s 0 (height p+2)))
  | .exSet i p,s => Tagged.sortedAll (if i = 0 then 1 else 2) (height p+2)
      (trans p (push s (if i = 0 then 1 else 2) (height p+2)))

theorem trans_put (p : Low) (s : Stacks) : trans (put p) s = Tagged.lowCode p (slots s) := by
  induction p generalizing s with
  | all k p h => cases k <;> simp [put,trans,Tagged.lowCode,h,Tagged.KindIndex,
      show ∀ s i, slots (push s 0 i) = (slots s).push .num i from fun s i => push_slots s .num i,
      show ∀ s i, slots (push s 1 i) = (slots s).push .real i from fun s i => push_slots s .real i]
  | rel i x y => simp [put,trans,Tagged.lowCode,show 4+(i+1)=5+i by omega]
  | _ => simp [put,trans,Tagged.lowCode, *]

theorem trans_emit (p : Full) (s : Stacks) : trans (emit p) s = Tagged.code p (slots s) := by
  induction p generalizing s with
  | all k p h => cases k <;> simp [emit,trans,Tagged.code,h,Tagged.KindIndex,
      show ∀ s i, slots (push s 0 i) = (slots s).push .num i from fun s i => push_slots s .num i,
      show ∀ s i, slots (push s 1 i) = (slots s).push .real i from fun s i => push_slots s .real i]
  | _ => simp [emit,trans,Tagged.code,trans_put, *]

theorem pr_push : Primrec (fun z : Stacks × ℕ × ℕ => push z.1 z.2.1 z.2.2) := by
  unfold push
  apply Primrec.ite
  · repeat' prc
  · repeat' prc
  · apply Primrec.ite <;> repeat' prc

theorem pr_addr : Primrec (fun z : ℕ × ℕ × List ℕ × ℕ => addr z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold addr
  repeat' first | with_reducible apply Primrec.list_length.comp | prc

variable {A : Type} [Primcodable A] {s : A → Stacks} {n k : A → ℕ}

theorem push_pr (hs : Primrec s) (hk : Primrec k) (hn : Primrec n) :
    Primrec (fun a => push (s a) (k a) (n a)) := pr_push.comp (hs.pair (hk.pair hn))

theorem addr_pr {l : A → List ℕ} {i : A → ℕ} (hd : Primrec n) (hk : Primrec k)
    (hl : Primrec l) (hi : Primrec i) : Primrec (fun a => addr (n a) (k a) (l a) (i a)) :=
  pr_addr.comp (hd.pair (hk.pair (hl.pair hi)))

theorem sort_pr : Primrec sortNo := by unfold sortNo; rec_pr <;> exact Primrec.id

theorem all_pr {p : A → Formula} (hk : Primrec k) (hn : Primrec n) (hp : Primrec p) :
    Primrec (fun a => Tagged.sortedAll (k a) (n a) (p a)) :=
  pr_neg (pr_ex hn (pr_neg (pr_neg (pr_and (pr_rel hk hn hn) (pr_neg hp)))))

macro "pr_t" : tactic => `(tactic| first
  | with_reducible first
      | apply addr_pr | apply all_pr | apply push_pr | apply sort_pr.comp
      | apply pr_height.comp | apply pr_span.comp
  | prc)

set_option maxHeartbeats 1800000 in
theorem pr_trans : Primrec (fun z : Stacks × Formula => trans z.2 z.1) := by
  apply fold _ (fun z => (if op z.2 < 5 then z.1 else
      push z.1 (sortNo z.2) (height (right z.2)+2),z.1)) (fun z =>
    let p := z.1.2
    let a := slots z.1.1
    let b := z.2.getD 0 (.eq 0 0)
    if op p = 0 then .eq (a.n (fst p)) (a.n (snd p)) else
    if op p = 1 then
      if fst p = 0 then .rel 4 (a.r (tag (snd p))) (a.f (val (snd p))) else
        .rel (4+fst p) (a.n (tag (snd p))) (a.n (val (snd p))) else
    if op p = 2 then .rel 3 (a.n (fst p)) (a.r (snd p)) else
    if op p = 3 then .neg b else if op p = 4 then .and b (z.2.getD 1 (.eq 0 0)) else
    Tagged.sortedAll (sortNo p) (height (right p)+2) b)
  · simp only [op,right,snd,arg]
    apply Primrec.pair
    · apply Primrec.ite <;> repeat' pr_t
    exact Primrec.fst
  · simp only [op,right,fst,snd,arg,slots]
    repeat' pr_t
  intro a p
  cases p <;> simp [calls,op,inside,left,right,fst,snd,arg,formulaCode,tag,val,read_code,trans,sortNo]

end
end R5UpperChecker
