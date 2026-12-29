import R5KFairMobileMatch
import R5KFairOrdinalTree
set_option autoImplicit false
noncomputable section
namespace R5KFairMobile
open Function R5KFairCompile R5KLogic R5KLowerGap
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded

abbrev U := ℕ ⊕ ℕ
abbrev Node := ℕ ⊕ Point

def index : ℕ ≃ U := (Equiv.swap 1 2).trans Equiv.natSumNatEquivNat.symm
@[simp] theorem index_zero : index 0 = .inl 0 := by decide
@[simp] theorem index_one : index 1 = .inl 1 := by decide

def embed : U → Node := Sum.map id fun n => ⟨⟨[]⟩,n⟩

def decode : Obj → Node
  | (n,[]) => embed (index n)
  | (n,a::s) => .inr ⟨⟨a::s⟩,n⟩

def encode : Node → Obj
  | .inl n => atom (index.symm (.inl n))
  | .inr ⟨⟨[]⟩,n⟩ => atom (index.symm (.inr n))
  | .inr ⟨⟨a::s⟩,n⟩ => (n,a::s)

@[simp] theorem encode_embed (u : U) : encode (embed u) = atom (index.symm u) := by cases u <;> rfl
@[simp] theorem encode_decode (x : Obj) : encode (decode x) = x := by
  rcases x with ⟨n,_|_⟩
  · rw [decode,encode_embed,Equiv.symm_apply_apply]; rfl
  rfl
@[simp] theorem decode_encode (x : Node) : decode (encode x) = x := by
  rcases x with n|⟨⟨_|_⟩,i⟩
  · rw [encode,atom,decode,Equiv.apply_symm_apply]; rfl
  · rw [encode,atom,decode,Equiv.apply_symm_apply]; rfl
  rfl

def R : Node → Node → Prop
  | .inl x,.inl y => Mem R5KFairOrdinal.V x y
  | .inl _,.inr _ => True
  | .inr _,.inl _ => False
  | .inr x,.inr y => x < y

def body : Body := fun _ _ x y => R (decode x) (decode y)
def V : Relation U := fun _ x y => R (embed x) (embed y)

def placeKey (f : X → X) (k : Key) : Key := ⟨k.names.map f⟩
def place (f : X → X) (p : Point) : Point := ⟨placeKey f p.key,p.num⟩
def mov (f : X → X) : Node → Node := Sum.map id (place f)
def usable (w : World) (k : Key) := ∀ i ∈ k.names, i ∈ w.S

theorem support (p : Point) : (encode (.inr p)).2 = p.key.names := by
  rcases p with ⟨⟨_|_⟩,n⟩ <;> rfl

@[simp] theorem decode_shift (f : X → X) (x : Obj) : decode (shift f x) = mov f (decode x) := by
  rcases x with ⟨n,_|_⟩
  · change embed (index n) = mov f (embed (index n)); cases index n <;> rfl
  rfl

variable {x y : Obj} {c : X} {p q : Point} {w v : World} {k : ℕ} {f : X → X}

theorem below_iff (s : List X) : (∀ i ∈ s, i < c) ↔ s.maximum < ↑c := by
  induction s with
  | nil => simp
  | cons a s ih => simp [List.maximum_cons,← ih]

theorem body_low : Low body := by
  intro v h x y c
  unfold body
  rw [← encode_decode x,← encode_decode y,decode_encode,decode_encode]
  cases decode x with
  | inl => intro _ _ _ m; cases m
  | inr p =>
    cases decode y with
    | inl => exact False.elim
    | inr q =>
      simp only [R,Below,support,below_iff]
      intro a b
      have le : p.key ≤ q.key := (Point.lt.mp a).elim le_of_lt fun e => e.1.le
      exact lt_of_le_of_lt (by
        rcases le.lt_or_eq with j|j
        · change p.key.code < q.key.code at j
          exact (Prod.Lex.lt_iff.mp j).elim le_of_lt fun e => e.1.le
        rw [j]) b

theorem body_full : Full body := by
  intro v h x c e
  unfold body
  rw [← encode_decode x,decode_encode]
  rw [← encode_decode x] at e
  generalize decode x = u at e ⊢; cases u with
  | inl => trivial
  | inr p =>
    change p < Point.mk ⟨[c]⟩ 0
    apply Point.lt.mpr; left
    apply Prod.Lex.lt_iff.mpr; left
    change p.key.names.maximum < [c].maximum
    rw [List.maximum_singleton,← below_iff,← support]; exact e

theorem key_mono (t : Keep w v k f) {a b : Key} (u : usable w a) (z : usable w b) (h : a < b) :
    placeKey f a < placeKey f b := by
  have strong : StrictMonoOn f (↑w.S : Set X) := fun _ i _ j => t.mono (whole i) (whole j)
  have maxEq {a : Key} (m : usable w a) : (placeKey f a).names.maximum = a.names.maximum.map f := by
    by_cases e : a.names = []
    · simp [placeKey,e]
    obtain ⟨x,l⟩ := WithBot.ne_bot_iff_exists.mp (List.maximum_ne_bot_of_ne_nil e)
    rw [← l,WithBot.map_coe]
    apply List.maximum_eq_coe_iff.mpr
    have hx := List.maximum_mem l.symm
    refine ⟨List.mem_map_of_mem hx,?_⟩
    intro y j; obtain ⟨a,r,rfl⟩ := List.mem_map.mp j
    exact strong.monotoneOn (m _ r) (m _ hx) (List.le_maximum_of_mem r l.symm)
  have lex {s r : List X} (m : ∀ x ∈ s, x ∈ w.S) (n : ∀ x ∈ r, x ∈ w.S) (lt : s < r) :
      s.map f < r.map f := by
    induction s generalizing r with
    | nil => cases r <;> simp_all only [List.map_nil,List.map_cons,List.nil_lt_cons,lt_self_iff_false]
    | cons a s ih =>
      cases r with
      | nil => simp at lt
      | cons b r =>
        rw [List.cons_lt_cons_iff] at lt
        rw [List.map_cons,List.map_cons,List.cons_lt_cons_iff]
        rcases lt with e|⟨rfl,e⟩
        · exact .inl (strong (m _ List.mem_cons_self) (n _ List.mem_cons_self) e)
        exact .inr ⟨rfl,ih (fun _ i => m _ (List.mem_cons_of_mem _ i))
          (fun _ i => n _ (List.mem_cons_of_mem _ i)) e⟩
  change a.code < b.code at h
  change (placeKey f a).code < (placeKey f b).code
  simp only [Key.code,Prod.Lex.lt_iff,ofLex_toLex,maxEq u,maxEq z] at h ⊢
  rcases h with h|⟨e,h⟩
  · left
    generalize l : a.names.maximum = x at *
    generalize r : b.names.maximum = y at *
    cases x <;> cases y <;> simp_all only [WithBot.map_bot,WithBot.map_coe,WithBot.bot_lt_coe,
      WithBot.coe_lt_coe,not_lt_bot,lt_self_iff_false]
    exact strong (u _ (List.maximum_mem l)) (z _ (List.maximum_mem r)) h
  exact .inr ⟨congrArg (WithBot.map f) e,lex u z h⟩

theorem place_lt (t : Keep w v k f) (a : usable w p.key) (b : usable w q.key) :
    place f p < place f q ↔ p < q := by
  have inc {x y : Point} (i : usable w x.key) (j : usable w y.key) (l : x < y) : place f x < place f y := by
    apply Point.lt.mpr
    rcases Point.lt.mp l with h|⟨e,h⟩
    · exact .inl (key_mono t i j h)
    exact .inr ⟨congrArg (placeKey f) e,h⟩
  refine ⟨fun h => ?_,inc a b⟩
  by_contra! e; rcases e.lt_or_eq with l|rfl
  · exact h.not_gt (inc b a l)
  exact lt_irrefl _ h
end R5KFairMobile
