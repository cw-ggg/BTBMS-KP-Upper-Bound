import R5TRNestPeel
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
namespace R5TRAdvance.Native
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRRegistration
open Primrec (fst snd const)
open R4Validity (enc)
open TBMS.Native (Expr)
noncomputable section
open TBMSY.BTBMS.NER.Raw (retain)
open R5TRNest (res)

def row (x : Expr) (a : Addr) := ((column x a).getD .nil).entries

def respond (x : Expr) (w : Slot) (a : Addr) := (retain (number a + 1) (number w.1 - number a)
  (row x a) ((row x w.1).take w.2)).head?

theorem pr_respond : Primrec (fun z : (Expr × Slot) × Addr => respond z.1.1 z.1.2 z.2) := by
  have w := snd.comp (@fst (Expr × Slot) Addr _ _)
  have a := @snd (Expr × Slot) Addr _ _
  have r := pr_number.comp a
  have d := Primrec.nat_sub.comp (pr_number.comp (fst.comp w)) r
  have h := (Primrec.succ.comp r).pair d
  have p : Primrec (fun z : Expr × Addr => row z.1 z.2) :=
    pr_entries.comp (Primrec.option_getD.comp pr_column (const TBMS.Native.Column.nil))
  have q := Primrec.list_take.comp (snd.comp w) (p.comp ((fst.comp fst).pair (fst.comp w)))
  unfold respond
  exact pr_first.comp (R5KProgram.pr_retain.comp (h.pair ((p.comp ((fst.comp fst).pair a)).pair q)))

def residual (x : Expr) (n : ℕ) (a : Addr) := respond x (ofNat Slot n) a

theorem pr_residual : Primrec (fun z : (Expr × ℕ) × Addr => residual z.1.1 z.1.2 z.2) := by
  unfold residual
  exact pr_respond.comp (((fst.comp fst).pair ((Primrec.ofNat Slot).comp (snd.comp fst))).pair snd)

def jump (x : Expr) (w : ℕ) (a : Addr) := (residual x w a).bind fun e => resolve a (e.1 - 1)
def move (x : Expr) (w : ℕ) (u : Option Addr) := u.bind (jump x w)
def walk (x : Expr) (w : ℕ) (a : Addr) (r : ℕ) := (move x w)^[r] (some a)

theorem pr_jump : Primrec (fun z : (Expr × ℕ) × Addr => jump z.1.1 z.1.2 z.2) :=
  Primrec.option_bind pr_residual (.mk (pr_resolve.comp ((snd.comp fst).pair
    (Primrec.nat_sub.comp (fst.comp snd) (const 1)))))

set_option maxHeartbeats 900000 in
theorem pr_walk : Primrec (fun z : ((Expr × ℕ) × Addr) × ℕ => walk z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  let A := ((Expr × ℕ) × Addr) × ℕ
  have u : Primrec (fun z : (Expr × ℕ) × Option Addr => move z.1.1 z.1.2 z.2) :=
    Primrec.option_bind snd (.mk (pr_jump.comp ((fst.comp fst).pair snd)))
  have b : Primrec₂ (fun (z : A) (p : ℕ × Option Addr) => move z.1.1.1 z.1.1.2 p.2) :=
    .mk (u.comp ((fst.comp (fst.comp fst)).pair (snd.comp snd)))
  have g : Primrec (fun z : A => some z.1.2) := Primrec.option_some.comp (snd.comp fst)
  refine (Primrec.nat_rec' snd g b).of_eq ?_
  rintro ⟨⟨⟨x,n⟩,a⟩,r⟩
  unfold walk
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply']; exact congrArg (move x n) ih

open BTBMS BTBMS.Scan

theorem rowEq (E : Forest) (a : Addr) : row (enc E) a =
    ((E.colAt (address a)).getD []).map R4Validity.cell := by
  rw [row,column_enc]; cases E.colAt (address a) <;> simp [R4Validity.entries,TBMS.Native.Column.entries]

theorem keys (E : Forest) (a : Addr) : actualKeys E (address a) =
    (R4Validity.keys (number a) ((E.colAt (address a)).getD [])).map (fun x : Key => (x : WithTop Key)) := by
  simp only [actualKeys,R4Validity.keys,number,List.map_map,Function.comp_def]

theorem jump_eq {E : Forest} {a t : Addr} {n q : ℕ}
    (lt : number a ≤ number t)
    (h : resp E (actualKeys E) (address a) (cutQuery (actualKeys E (address t)) n) = some q) :
    jump (enc E) (encode (t,n)) a = resolve a q := by
  unfold resp at h
  rw [cutQuery,cursor_nu,keys,keys,←List.map_take,cursor_map WithTop.coe_strictMono,
    ←cursor_eq_scanCount,Option.map_eq_some_iff] at h
  obtain ⟨⟨p,H⟩,g,rfl⟩ := h
  unfold jump residual
  rw [ofNat_encode,respond]
  simp only [rowEq,←List.map_take,R4Validity.retain_eq lt,List.head?_map,List.head?_drop]
  simp only [R4Validity.keys] at g
  simp only [R4Validity.keys,List.map_take,g]; rfl
end
end R5TRAdvance.Native
