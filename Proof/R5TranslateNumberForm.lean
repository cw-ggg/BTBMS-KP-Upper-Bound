import R5TranslateNumberRead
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
open OneY.PairPTO.ACA.Second
open R5TranslatePool (Diagram AtomRule)
open R5UpperChecker (checker)
open R5TranslateRows (Decoder)

/-- 外层有限的公式骨架。各程序号、量词名字可取内部参数。 -/
inductive Form where
  | eqn (x y : T)
  | rel (k : T) (x y : ℕ)
  | flex (k x y : T)
  | mem (x y : T)
  | nt (p : Form)
  | con (p q : Form)
  | ex (s : Bool) (x : T) (p : Form)

namespace Form

noncomputable def code : Form → T
  | .eqn x y => T.eqn x y
  | .rel k x y => T.rel k x y
  | .flex k x y => T.pair (.lit 1) (T.pair k (T.pair x y))
  | .mem x y => T.mem x y
  | .nt p => T.nt p.code
  | .con p q => T.conj p.code q.code
  | .ex false x p => T.someN x p.code
  | .ex true x p => T.someS x p.code

variable (P : Machine.Parts checker) (z : N L)

noncomputable def eval (F : R5UpperTruth.Frame L) : Form → Env L → Prop
  | .eqn x y,ρ => ρ false (x.eval R z) = ρ false (y.eval R z)
  | .rel k x y,ρ => runAt P (k.eval R z) (ρ false (num R x)) (ρ false (num R y))
  | .flex k x y,ρ => runAt P (k.eval R z) (ρ false (x.eval R z)) (ρ false (y.eval R z))
  | .mem x y,ρ => Mem (inL V) (ρ false (x.eval R z)) (ρ true (y.eval R z))
  | .nt p,ρ => ¬eval F p ρ
  | .con p q,ρ => eval F p ρ ∧ eval F q ρ
  | .ex s x p,ρ => ∃ y, Mem (inL V) y (dom F s) ∧ eval F p (push ρ s (x.eval R z) y)

/-- 只索取本模板出现的关系号。 -/
noncomputable def Uses (a : N L → Prop) : Form → Prop
  | .eqn _ _ | .mem _ _ => True
  | .rel k _ _ | .flex k _ _ => a (k.eval R z)
  | .nt p | .ex _ _ p => Uses a p
  | .con p q => Uses a p ∧ Uses a q

variable {R J P z} {A : AtomRule (inL V)} {Q : Diagram R A} {Y : Obj V}

def Atom (R : RawModel (E L)) (J : F.Context G) (A : AtomRule (inL V))
    (P : Machine.Parts checker) (k : N L) := AtomAt J A (mark R k) (runAt P k)

theorem read (D : Decoder R Q.d Y Q.I) (tags : Tags R J A) (p : Form)
    (all : p.Uses R z (Atom R J A P)) : Reads J Q (p.code.eval R z) (p.eval R P z F) := by
  induction p with
  | eqn x y => exact R5TranslateNumber.eqn
  | rel k x y | flex k x y => exact R5TranslateNumber.rel (P:=P) all
  | mem x y => exact R5TranslateNumber.mem tags
  | nt _ ih => exact R5TranslateNumber.nt D (ih all)
  | con _ _ ih jh => exact both D (ih all.1) (jh all.2)
  | ex s x _ ih =>
    cases s
    · exact bind D tags false (x:=x.eval R z) (ih all)
    exact bind D tags true (x:=x.eval R z) (ih all)

def arr (p q : Form) := nt (con p q.nt)
def iff' (p q : Form) := con (arr p q) (arr q p)
def every (s : Bool) (x : T) (p : Form) := nt (ex s x p.nt)
def all (x : ℕ) (p : Form) := every false (.lit x) p
def some (x : ℕ) (p : Form) := ex false (.lit x) p

noncomputable def fixed : Formula → Form
  | .eq i j => eqn (.lit i) (.lit j)
  | .rel k i j => rel (.lit k) i j
  | .mem i j => mem (.lit i) (.lit j)
  | .neg p => nt (fixed p)
  | .and p q => con (fixed p) (fixed q)
  | .ex i p => some i (fixed p)
  | .exSet i p => ex true (.lit i) (fixed p)

theorem fixed_code (p : Formula) : (fixed p).code = T.fixed p := by
  induction p <;> simp only [fixed,some,code,T.fixed, *]

variable (R P z F) (ρ : Env L)

omit [LinearOrder (N L)] [_root_.Zero (N L)] in
theorem run_num (k x y : N L) : runAt P k x.val y.val ↔ R5TranslateImp.runs (Fuel P) k x y := by
  constructor
  · rintro ⟨a,b,u,v,t⟩
    rwa [← show a=x from Subtype.ext u,← show b=y from Subtype.ext v]
  exact fun t => ⟨x,y,rfl,rfl,t⟩

theorem arr_iff (p q : Form) : eval R P z F (arr p q) ρ ↔ (eval R P z F p ρ → eval R P z F q ρ) := by
  simp only [arr,eval,not_and,not_not]

theorem both_iff (p q : Form) : eval R P z F (iff' p q) ρ ↔ (eval R P z F p ρ ↔ eval R P z F q ρ) := by
  rw [iff',eval,arr_iff,arr_iff]; exact iff_iff_implies_and_implies.symm

theorem every_iff (s : Bool) (x : T) (p : Form) : eval R P z F (every s x p) ρ ↔
    ∀ y, Mem (inL V) y (dom F s) → eval R P z F p (push ρ s (x.eval R z) y) := by
  simp only [every,eval,not_exists,not_and,not_not]

theorem all_iff (i : ℕ) (p : Form) : eval R P z F (all i p) ρ ↔
    ∀ y : N L, eval R P z F p (push ρ false (num R i) y.val) := by
  rw [all,every_iff]
  exact ⟨fun h y => h _ y.property,fun h y m => h ⟨y,m⟩⟩

theorem some_iff (i : ℕ) (p : Form) : eval R P z F (some i p) ρ ↔
    ∃ y : N L, eval R P z F p (push ρ false (num R i) y.val) := by
  rw [some,eval]
  exact ⟨fun ⟨y,m,h⟩ => ⟨⟨y,m⟩,h⟩,fun ⟨y,h⟩ => ⟨_,y.property,h⟩⟩
end Form
end
end R5TranslateNumber
