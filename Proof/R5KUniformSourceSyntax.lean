import R5KUniformSourceRows

/-! 原 WO 的纯程序公式。先独立编译有限个公式模板。 -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 4000
noncomputable section
namespace R5KUniformSource.Syntax
open Nat.Partrec (Code)
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OmegaY.PTO.Gap Thin R5UpperChecker
open Formula
variable {A : Type} [Primcodable A] {w x y z : A → ℕ} {p q : A → Formula}

theorem allP (i : Primrec x) (u : Primrec p) : Primrec (fun a => Formula.all (x a) (p a)) :=
  pr_neg (pr_ex i (pr_neg u))

theorem bdP (i : Primrec x) (j : Primrec y) (u : Primrec p) :
    Primrec (fun a => bounded (x a) (y a) (p a)) :=
  pr_ex i (pr_and (pr_rel (Primrec.const _) i j) u)

theorem altP (i : Primrec p) (j : Primrec q) : Primrec (fun a => alt (p a) (q a)) :=
  pr_neg (pr_and (pr_neg i) (pr_neg j))

theorem zeroP (i : Primrec x) : Primrec (fun a => Index.zero (x a)) := by
  simp only [Index.zero,bel]; repeat' first | with_reducible apply allP | pr_f | assumption

theorem succP (i : Primrec x) (j : Primrec y) : Primrec (fun a => Check.succOf (x a) (y a)) := by
  simp only [Check.succOf,iffF,bel]
  repeat' first | with_reducible apply allP | with_reducible apply altP | with_reducible apply pr_imp | pr_f | assumption

theorem doubleP (i : Primrec x) (j : Primrec y) (k : Primrec z) :
    Primrec (fun a => Graph.double (x a) (y a) (z a)) := by
  simp only [Graph.double,Graph.both,Graph.either]
  repeat' first | with_reducible apply allP | with_reducible apply pr_imp | pr_f | assumption

theorem entryP (i : Primrec x) (j : Primrec y) (k : Primrec z) :
    Primrec (fun a => Graph.entry (x a) (y a) (z a)) := by
  simp only [Graph.entry,Graph.pair]
  repeat' first | with_reducible apply doubleP | pr_f | assumption

theorem addP (l : Primrec w) (i : Primrec x) (j : Primrec y) (k : Primrec z) :
    Primrec (fun a => NatPlus.add (w a) (x a) (y a) (z a)) := by
  simp only [NatPlus.add,NatPlus.cert,NatPlus.valid,NatPlus.plusRule,bel]
  repeat' with_reducible first
    | apply entryP | apply allP | apply pr_imp | apply altP | apply bdP | apply zeroP | apply succP | pr_f | assumption

theorem mulP (l : Primrec w) (i : Primrec x) (j : Primrec y) (k : Primrec z) :
    Primrec (fun a => NatPlus.mul (w a) (x a) (y a) (z a)) := by
  simp only [NatPlus.mul,NatPlus.cert,NatPlus.valid,NatPlus.mulRule,bel]
  repeat' with_reducible first
    | apply addP | apply entryP | apply allP | apply pr_imp | apply altP | apply bdP | apply zeroP | apply succP | pr_f | assumption

theorem pairingP (l : Primrec w) (i : Primrec x) (j : Primrec y) (k : Primrec z) :
    Primrec (fun a => BareRun.pairing (w a) (x a) (y a) (z a)) := by
  simp only [BareRun.pairing,bel]
  repeat' with_reducible first
    | apply addP | apply mulP | apply altP | apply bdP | pr_f | assumption

theorem restrictP : Primrec Thin.restrict := by
  apply simple _ (fun z =>
    let p := z.1
    let b := z.2.getD 0 (.eq 0 0)
    if op p < 2 then p else if op p = 3 then b.neg else
    if op p = 4 then b.and (z.2.getD 1 (.eq 0 0)) else
    if op p = 5 then Formula.ex (fst p) ((Thin.tag 9 (fst p)).and b) else .eq 0 0)
  · simp only [op,fst,arg,Thin.tag]; repeat' first | pr_f | apply Primrec.ite
  intro p
  cases p <;> simp [calls,op,left,right,R5UpperChecker.inside,fst,snd,arg,formulaCode,
    R5UpperChecker.tag,val,read_code,Thin.restrict]

abbrev Args := ℕ × ℕ × ℕ
abbrev Task := Code × Args

def precArgs (z : Args) :=
  let (w,x,y) := z
  let a := w+x+y+1
  let f := w+a+(a+1)+y+1
  let i := f+w+a+1
  let v := i+1
  let t := w+a+(i+2)+(i+3)+v+1+1
  ((w,a,v),(w,t,v))

def dispatch {X Y : Type} (u v b e : X → Y) (f g h : X → Code → Code → Y)
    (x : X) (c : Code) : Y := Code.recOn c (u x) (v x) (b x) (e x)
    (fun i j _ _ => f x i j) (fun i j _ _ => g x i j) (fun i j _ _ => h x i j)
    (fun _ _ => u x)

theorem dispatchP {X Y : Type} [Primcodable X] [Primcodable Y] {u v b e : X → Y}
    {f g h : X → Code → Code → Y} {c : X → Code}
    (C : Primrec c) (U : Primrec u) (V : Primrec v) (B : Primrec b) (E : Primrec e)
    (F : Primrec (fun a : X × Code × Code => f a.1 a.2.1 a.2.2))
    (G : Primrec (fun a : X × Code × Code => g a.1 a.2.1 a.2.2))
    (H : Primrec (fun a : X × Code × Code => h a.1 a.2.1 a.2.2)) :
    Primrec (fun x => dispatch u v b e f g h x (c x)) := by
  have k : Primrec (fun t : X × Code × Code × Y × Y => (t.1,t.2.1,t.2.2.1)) := by repeat' pr_f
  exact Code.primrec_recOn C U V B E (pr:=fun x i j _ _ => f x i j) (F.comp k)
    (co:=fun x i j _ _ => g x i j) (G.comp k) (pc:=fun x i j _ _ => h x i j) (H.comp k)
    (rf:=fun x _ _ => u x) (U.comp Primrec.fst)

def children (z : Task) : List Task := dispatch (fun _ => []) (fun _ => [])
  (fun _ => []) (fun _ => [])
  (fun t a b => let (w,x,y) := t.2; let i := w+x+y+1; [(a,w,x,i),(b,w,x,i+1)])
  (fun t a b => let (w,x,y) := t.2; let i := w+x+y+1; [(b,w,x,i),(a,w,i,y)])
  (fun t a b => [(a,(precArgs t.2).1),(b,(precArgs t.2).2)]) z z.1

theorem childrenP : Primrec children := by
  unfold children
  apply dispatchP
  all_goals try simp only [precArgs]
  all_goals repeat' pr_f

def height (c : Code) : ℕ := Code.recOn c 0 0 0 0 (fun _ _ i j => i+j+1)
  (fun _ _ i j => i+j+1) (fun _ _ i j => i+j+1) (fun _ _ => 0)

theorem heightP : Primrec height := by
  exact Code.primrec_recOn Primrec.id (Primrec.const 0) (Primrec.const 0)
    (Primrec.const 0) (Primrec.const 0)
    (pr:=fun _ _ _ i j => i+j+1) (by repeat' pr_f)
    (co:=fun _ _ _ i j => i+j+1) (by repeat' pr_f)
    (pc:=fun _ _ _ i j => i+j+1) (by repeat' pr_f)
    (rf:=fun _ _ _ => 0) (Primrec.const 0)
end R5KUniformSource.Syntax
