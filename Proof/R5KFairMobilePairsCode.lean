import R5KFairMobilePairsFiber
set_option autoImplicit false
noncomputable section
namespace R5KFairMobilePairs
open Function R5KFairCompile R5KLogic R5KLowerGap R5KFairMobile Point
open R5KLowerRestart.FairRun (X)
open GapStudy.Separation OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second R4Logic Val.Bounded
open Raw
variable {l r : List X} {f g : X → X} {p q : Point}
def here (l : List X) := {a | a ∈ l}
def goodP (l : List X) (p : Point) := p.key.names ⊆ l
theorem key_strict (strong : StrictMonoOn f (here l)) {a b : Key} (u : a.names ⊆ l) (z : b.names ⊆ l) (h : a < b) :
    placeKey f a < placeKey f b := by
  have maxEq {a : Key} (m : a.names ⊆ l) : (placeKey f a).names.maximum = a.names.maximum.map f := by
    by_cases e : a.names = []
    · simp [placeKey,e]
    obtain ⟨x,l⟩ := WithBot.ne_bot_iff_exists.mp (List.maximum_ne_bot_of_ne_nil e)
    rw [← l,WithBot.map_coe]
    apply List.maximum_eq_coe_iff.mpr
    have hx := List.maximum_mem l.symm
    refine ⟨List.mem_map_of_mem hx,?_⟩
    intro y j; obtain ⟨a,r,rfl⟩ := List.mem_map.mp j
    exact strong.monotoneOn (m r) (m hx) (List.le_maximum_of_mem r l.symm)
  have lex {s r : List X} (m : ∀ x ∈ s, x ∈ l) (n : ∀ x ∈ r, x ∈ l) (lt : s < r) :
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
    exact strong (u (List.maximum_mem l)) (z (List.maximum_mem r)) h
  exact .inr ⟨congrArg (WithBot.map f) e,lex u z h⟩

theorem place_strict (strong : StrictMonoOn f (here l)) (a : goodP l p) (b : goodP l q) :
    place f p < place f q ↔ p < q := by
  have inc {x y : Point} (i : goodP l x) (j : goodP l y) (l : x < y) : place f x < place f y := by
    apply Point.lt.mpr
    rcases Point.lt.mp l with h|⟨e,h⟩
    · exact .inl (key_strict strong i j h)
    exact .inr ⟨congrArg (placeKey f) e,h⟩
  refine ⟨fun h => ?_,inc a b⟩
  by_contra! e; rcases e.lt_or_eq with l|rfl
  · exact h.not_gt (inc b a l)
  exact lt_irrefl _ h
structure Move (l r : List X) (f : X → X) : Prop where
  inc : StrictMonoOn f (here l)
  eq : l.map f = r

theorem Move.comp {t : List X} (b : Move r t g) (a : Move l r f) : Move l t (g ∘ f) :=
  ⟨b.inc.comp a.inc (by intro x m; rw [← a.eq]; exact List.mem_map_of_mem m),by rw [← List.map_map,a.eq,b.eq]⟩
theorem Move.inv (a : Move l r f) : ∃ g, Move r l g := by
  letI : Nonempty X := ⟨R5KLowerRestart.FairRun.a⟩
  let g := invFunOn f (here l)
  have e {x} (m : x ∈ l) : g (f x) = x := a.inc.injOn.leftInvOn_invFunOn m
  rw [← a.eq]
  refine ⟨g,?_,?_⟩
  · intro x m y b h
    obtain ⟨u,j,rfl⟩ := List.mem_map.mp m; obtain ⟨v,k,rfl⟩ := List.mem_map.mp b
    rw [e j,e k]; exact (a.inc.lt_iff_lt j k).mp h
  rw [List.map_map,List.map_congr_left (f := g ∘ f) (g := id) (fun _ m => e m),List.map_id]

theorem same {x : Raw} (e : names x = l) (a : Move l r f) (b : Move l r g) :
    act (place f) x = act (place g) x := by
  apply act_ext; intro p m
  have t := List.map_inj_left.mp (a.eq.trans b.eq.symm)
  unfold place placeKey; congr 2
  exact List.map_congr_left fun i j => t i (e ▸ List.mem_flatMap.mpr ⟨p,m,j⟩)

def convert (a : Move l r f) (x : Fiber l) : Fiber r :=
  ⟨act (place f) x.val, valid_act (P := goodP l) (by intro _ i _ j; exact (place_strict a.inc i j).mpr)
    (by intro p m i b; rw [← x.property.2]; exact List.mem_flatMap.mpr ⟨p,m,b⟩) x.property.1,
    by rw [names_act,x.property.2,a.eq]⟩

theorem convert_same (a : Move l r f) (b : Move l r g) (x : Fiber l) : convert a x = convert b x :=
  Subtype.ext (same x.property.2 a b)

theorem moveId (l) : Move l l id := ⟨strictMono_id.strictMonoOn _,List.map_id _⟩
theorem cv_id (x : Fiber l) : convert (moveId l) x = x :=
  Subtype.ext (act_eq (f := place id) (by intro p _; simp [place,placeKey]))
theorem cv_comp {t : List X} (b : Move r t g) (a : Move l r f) (x : Fiber l) :
    convert b (convert a x) = convert (b.comp a) x := by
  apply Subtype.ext
  change act (place g) (act (place f) x.val) = _
  rw [act_act]; exact act_ext (by intro p _; simp [place,placeKey])

def iso (a : Move l r f) : Fiber l ≃ Fiber r where
  toFun := convert a
  invFun := convert a.inv.choose_spec
  left_inv x := by rw [cv_comp,convert_same _ (moveId _),cv_id]
  right_inv x := by rw [cv_comp,convert_same _ (moveId _),cv_id]

def orbits : Setoid (List X) := ⟨fun s t => ∃ h, Move s t h,
  fun s => ⟨_,moveId s⟩, fun ⟨_,a⟩ => a.inv,
  fun ⟨_,a⟩ ⟨_,b⟩ => ⟨_,b.comp a⟩⟩
def rep (l : List X) := (Quotient.mk orbits l).out
theorem has_move (l : List X) : ∃ f, Move (rep l) l f :=
  Quotient.exact (Quotient.out_eq (Quotient.mk orbits l))
def enumerate (l : List X) := (init (rep l)).trans (iso (has_move l).choose_spec)
theorem enum_map (a : Move l r f) (n : ℕ) : enumerate r n = convert a (enumerate l n) := by
  have e : rep r = rep l := congrArg Quotient.out (Quotient.sound (show orbits.r r l from a.inv))
  change convert (has_move r).choose_spec _ = convert a (convert (has_move l).choose_spec _)
  rw [cv_comp]
  generalize (has_move r).choose_spec = h
  exact (show ∀ (b : List X) (d : b = rep l) (f : X → X) (t : Move b r f),
    convert t (init b n) = convert (a.comp (has_move l).choose_spec) (init (rep l) n) from by
      rintro _ rfl _ _; exact convert_same ..) _ e _ h

def number : (l : List X) → ℕ ≃ Fiber l
  | [] => initial
  | x::s => enumerate (x::s)

def read (x : Obj) := (number x.2 x.1).val
theorem read_ok (x : Obj) : Valid (read x) := (number x.2 x.1).property.1
@[simp] theorem read_names (x : Obj) : names (read x) = x.2 := (number x.2 x.1).property.2
@[simp] theorem read_zero : read (atom 0) = Raw.pure 0 := congrArg Subtype.val origin_zero
@[simp] theorem read_one : read (atom 1) = Raw.pure 1 := congrArg Subtype.val origin_one

theorem read_inj : Injective read := by
  rintro ⟨n,l⟩ ⟨m,r⟩ d
  have e : l = r := by rw [← show names (read (n,l)) = l from read_names _,d,read_names]
  subst r; exact Prod.ext ((number l).injective (Subtype.ext d)) rfl

theorem read_surj (x : Raw) (h : Valid x) : ∃ y, read y = x :=
  ⟨((number (names x)).symm ⟨x,h,rfl⟩,names x),congrArg Subtype.val ((number _).apply_symm_apply _)⟩
@[simp] theorem read_cut (c : X) : read (cut c) = cap ⟨⟨[c]⟩,0⟩ := by
  classical
  let a := (has_move [c]).choose_spec
  have i : init (rep [c]) 0 = spot (rep [c]) 0 := Equiv.swap_apply_left _ _
  change (convert a (init _ 0)).val = _
  rw [i]; change cap ⟨⟨_⟩,0⟩ = _; rw [a.eq]

theorem read_shift {w v : World} {k : ℕ} {x : Obj} (t : Keep w v k f) (b : Avail w x) :
    read (shift f x) = act (place f) (read x) := by
  have a : Move x.2 (x.2.map f) f := ⟨fun _ i _ j => t.mono (whole (b _ i)) (whole (b _ j)),rfl⟩
  rcases x with ⟨n,_|⟨x,l⟩⟩
  · symm; exact (congrArg Subtype.val (convert_same a (moveId _) (initial n))).trans
      (congrArg Subtype.val (cv_id (initial n)))
  exact congrArg Subtype.val (enum_map a n)
end R5KFairMobilePairs
