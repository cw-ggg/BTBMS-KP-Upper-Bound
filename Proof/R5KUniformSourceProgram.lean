import R5KUniformSourceSyntax

/-! 变环境的程序展开。只处理 plain 码，子调用按程序高度严格下降。 -/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 5000
noncomputable section
namespace R5KUniformSource.Syntax
open Nat.Partrec (Code)
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OmegaY.PTO.Gap Thin R5UpperChecker
open Formula

def precBody (w x y : ℕ) (p q : Formula) :=
  let a := w+x+y+1
  let f := w+a+(a+1)+y+1
  let i := f+w+a+1
  let v := i+1
  let j := i+2
  let u := i+3
  let s := w+a+j+u+v+1
  let t := s+1
  let tick := bounded s w (bounded t w (.and (BareRun.pairing w j u s)
    (.and (BareRun.pairing w a s t) q)))
  let valid := Formula.all i (.all v (.imp (.and (bel i w) (.and (bel v w) (Graph.entry f i v)))
    (alt (.and (Index.zero i) p) (bounded j w (bounded u w (.and (Check.succOf j i)
      (.and (Graph.entry f j u) tick)))))))
  bounded a w (bounded (a+1) w (.and (BareRun.pairing w a (a+1) x)
    (.ex f (.and (Graph.entry f (a+1) y) valid))))

abbrev Input := Task × List Formula

def build (z : Input) :=
  let w := z.1.2.1
  let x := z.1.2.2.1
  let y := z.1.2.2.2
  let p := z.2.getD 0 (.eq 0 0)
  let q := z.2.getD 1 (.eq 0 0)
  let i := w+x+y+1
  dispatch (fun u => Index.zero u.1.2.2) (fun u => Check.succOf u.1.2.1 u.1.2.2)
    (fun u => let (r,a,b) := u.1; let m := r+a+b+1; bounded m r (BareRun.pairing r b m a))
    (fun u => let (r,a,b) := u.1; let m := r+a+b+1; bounded m r (BareRun.pairing r m b a))
    (fun u _ _ => let (r,_,b) := u.1; let (m,l,k) := u.2
                  bounded m r (bounded (m+1) r (.and l (.and k (BareRun.pairing r m (m+1) b)))))
    (fun u _ _ => bounded u.2.1 u.1.1 (.and u.2.2.1 u.2.2.2))
    (fun u _ _ => precBody u.1.1 u.1.2.1 u.1.2.2 u.2.2.1 u.2.2.2)
    ((w,x,y),i,p,q) z.1.1

theorem precP {A : Type} [Primcodable A] {w x y : A → ℕ} {p q : A → Formula}
    (l : Primrec w) (i : Primrec x) (j : Primrec y) (u : Primrec p) (v : Primrec q) :
    Primrec (fun a => precBody (w a) (x a) (y a) (p a) (q a)) := by
  simp only [precBody,bel]
  repeat' with_reducible first
    | apply pairingP | apply entryP | apply zeroP | apply succP | apply bdP | apply altP
    | apply allP | apply pr_imp | pr_f | assumption

def run (z : Task) := (BareRun.program (RawSyntax.plain z.1)).form z.2.1 z.2.2.1 z.2.2.2

theorem short (u v : Task) (e : v ∈ children u) : height v.1 < height u.1 := by
  rcases u with ⟨c,w,x,y⟩
  cases c <;> simp [children,dispatch] at e
  all_goals rcases e with rfl|rfl <;> simp [height]

theorem applyP {X Y A : Type} [Primcodable X] [Primcodable Y] [Primcodable A]
    {u v b e : X → Y} {f g h : X → Code → Code → Y} {c : A → Code} {a : A → X}
    (D : Primrec a) (C : Primrec c) (U : Primrec u) (V : Primrec v) (B : Primrec b) (E : Primrec e)
    (F : Primrec (fun a : X × Code × Code => f a.1 a.2.1 a.2.2))
    (G : Primrec (fun a : X × Code × Code => g a.1 a.2.1 a.2.2))
    (H : Primrec (fun a : X × Code × Code => h a.1 a.2.1 a.2.2)) :
    Primrec (fun x => dispatch u v b e f g h (a x) (c x)) := by
  have k : Primrec (fun t : A × Code × Code => (a t.1,t.2)) := (D.comp Primrec.fst).pair Primrec.snd
  exact dispatchP C (U.comp D) (V.comp D) (B.comp D) (E.comp D)
    (f:=fun t => f (a t)) (F.comp k) (g:=fun t => g (a t)) (G.comp k)
    (h:=fun t => h (a t)) (H.comp k)

theorem buildP : Primrec build := by
  unfold build
  apply applyP
  all_goals repeat' with_reducible first
    | apply precP | apply pairingP | apply zeroP | apply succP | apply bdP | pr_f

theorem runP : Primrec run := by
  apply Primrec.nat_omega_rec' run (m:=fun z => height z.1)
    (g:=fun z l => some (build (z,l))) (heightP.comp Primrec.fst) childrenP
    (.mk (Primrec.option_some.comp buildP)) short
  rintro ⟨c,w,x,y⟩
  cases c <;> rfl
end R5KUniformSource.Syntax
