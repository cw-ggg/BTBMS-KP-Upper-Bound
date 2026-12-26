import R5UpperCheckerCode

/-! 带环境的递归。对每个节点单独计算两个子环境，下降量仅看公式。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5UpperChecker
open OneY.PairPTO.ACA.Second
noncomputable section
variable {A B : Type} [Primcodable A] [Primcodable B]

def op (p : Formula) := tag (formulaCode p)
def arg (p : Formula) := val (formulaCode p)
def fst (p : Formula) := tag (arg p)
def snd (p : Formula) := val (arg p)
def left (p : Formula) := read (fst p)
def right (p : Formula) := read (snd p)
def inside (p : Formula) := read (arg p)

def calls (down : A × Formula → A × A) (u : A × Formula) :=
  if op u.2 < 3 then [] else
  if op u.2 = 3 then [((down u).1,inside u.2)] else
  if op u.2 = 4 then [((down u).1,left u.2),((down u).2,right u.2)] else
  [((down u).1,right u.2)]

theorem pr_calls {down : A × Formula → A × A} (h : Primrec down) : Primrec (calls down) := by
  unfold calls op inside left right fst snd arg
  repeat' first | with_reducible apply h.comp | pr_f

omit [Primcodable A] in
theorem smaller (down : A × Formula → A × A) (u v : A × Formula) (h : v ∈ calls down u) :
    formulaCode v.2 < formulaCode u.2 := by
  rcases u with ⟨a,p⟩
  cases p <;> simp [calls,op,inside,left,right,fst,snd,arg,formulaCode,tag,val,read_code] at h
  all_goals
    first | subst v | rcases h with rfl|rfl
    all_goals
      simp only [formulaCode]
      first | exact lt _ _ (by decide) | exact (Nat.left_le_pair _ _).trans_lt (lt _ _ (by decide))
            | exact (Nat.right_le_pair _ _).trans_lt (lt _ _ (by decide))

theorem fold (f : A × Formula → B) (down : A × Formula → A × A)
    (step : (A × Formula) × List B → B)
    (d : Primrec down) (s : Primrec step)
    (e : ∀ a p, step ((a,p),(calls down (a,p)).map f) = f (a,p)) : Primrec f := by
  apply Primrec.nat_omega_rec' f (m:=fun u => formulaCode u.2)
    (g:=fun u l => some (step (u,l))) (pr_code.comp Primrec.snd) (pr_calls d)
    (.mk (Primrec.option_some.comp s)) (smaller _)
  exact fun ⟨a,p⟩ => congrArg some (e a p)

theorem simple (f : Formula → B) (step : Formula × List B → B)
    (s : Primrec step)
    (e : ∀ p, step (p,(calls (fun _ : Unit × Formula => ((),())) ((),p)).map (fun x => f x.2)) = f p) :
    Primrec f := by
  have h := fold (fun x : Unit × Formula => f x.2) (fun _ => ((),()))
    (fun z => step (z.1.2,z.2)) (Primrec.const _)
    (s.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)) (fun _ p => e p)
  exact h.comp ((Primrec.const ()).pair Primrec.id)

macro "prc" : tactic => `(tactic| first
  | pr_f | apply Primrec.nat_max.comp | apply Primrec.ite | apply Primrec.nat_le.comp)

theorem pr_bound : Primrec Formula.bound := by
  apply simple _ (fun z =>
    let p := z.1
    let b := z.2.getD 0 0
    if op p = 1 then max (tag (snd p)+1) (val (snd p)+1) else
    if op p < 3 then max (fst p+1) (snd p+1) else
    if op p = 3 then b else if op p = 4 then max b (z.2.getD 1 0) else max (fst p+1) b)
  · simp only [op,fst,snd,arg]
    repeat' prc
  intro p
  cases p <;> simp [calls,op,left,right,inside,fst,snd,arg,formulaCode,tag,val,read_code,Formula.bound]

end
end R5UpperChecker
