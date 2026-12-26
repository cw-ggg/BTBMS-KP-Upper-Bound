import R5TRNestReach
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 3000
namespace R5TRNest
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open OmegaY.PTO.Sentence GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRRegistration
open Primrec (fst snd const)
open R4Validity (enc)
open TBMS.Native (Expr)
noncomputable section
open R5TRPropagate (zeros pr_zeros)
open BTBMS BTBMS.Scan

def query (n : ℕ) := List.replicate n (key 0 Tree.empty)

theorem consumed (a n : ℕ) (l : BTBMS.Column) (h : n ≤ zeros (R4Validity.col l).entries) :
    (l.map (fun x => key a x.2)).take n = query n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => simp [R4Validity.entries,zeros] at h
    | cons e l =>
      obtain ⟨p,H⟩ := e
      simp only [R4Validity.entries,List.map_cons,R4Validity.cell,zeros,List.foldr_cons] at h
      split at h
      · rename_i eq
        have u := R4Validity.enc_injective (eq.trans R4Validity.enc_empty.symm)
        have r := ih l (by rw [R4Validity.entries]; exact Nat.le_of_succ_le_succ h)
        rw [List.map_cons,List.take_succ_cons,r,u,key_nil a,
          query,query,List.replicate_succ]
      omega

theorem cursor_query (a n : ℕ) (l : BTBMS.Column) :
    Scan.cursor (l.map (fun x => key a x.2)) (query n) = min n (zeros (R4Validity.col l).entries) := by
  induction n generalizing l with
  | zero => rw [show query 0 = [] from rfl,cursor_nil_right,Nat.zero_min]
  | succ n ih =>
    rw [query,List.replicate_succ]
    cases l with
    | nil => simp [R4Validity.entries,zeros,Scan.cursor]
    | cons e l =>
      obtain ⟨p,H⟩ := e
      have eq : enc H = Expr.nil ↔ H = Tree.empty := by
        rw [←R4Validity.enc_empty,R4Validity.enc_injective.eq_iff]
      simp only [R4Validity.entries,List.map_cons,R4Validity.cell,zeros,List.foldr_cons,eq]
      by_cases h : H = Tree.empty
      · rw [if_pos h,h,key_nil a,Scan.cursor,if_neg (lt_irrefl _),if_pos rfl,Nat.succ_min_succ]
        have r := ih l
        rw [R4Validity.entries] at r
        exact congrArg Nat.succ r
      have t := key_pos h a
      rw [if_neg h,Scan.cursor,if_neg t.not_gt,if_neg t.ne',Nat.min_zero]
      have r := ih ((p,H)::l)
      simp only [R4Validity.entries,List.map_cons,R4Validity.cell,zeros,List.foldr_cons,eq,
        if_neg h,Nat.min_zero] at r
      exact r


def residual (x : Expr) (n : ℕ) (a : Addr) :=
  (column x a).bind fun c => c.entries[min n (zeros c.entries)]?

def jump (x : Expr) (n : ℕ) (a : Addr) :=
  (residual x n a).bind fun e => resolve a (e.1 - 1)

def move (x : Expr) (n : ℕ) (u : Option Addr) := u.bind (jump x n)

def walk (x : Expr) (n : ℕ) (a : Addr) (r : ℕ) := (move x n)^[r] (some a)

theorem pr_residual : Primrec (fun z : (Expr × ℕ) × Addr => residual z.1.1 z.1.2 z.2) :=
  Primrec.option_bind (pr_column.comp ((fst.comp fst).pair snd))
    (.mk (Primrec.list_getElem?.comp (pr_entries.comp snd)
      (Primrec.nat_min.comp (snd.comp (fst.comp fst)) (pr_zeros.comp snd))))

theorem pr_jump : Primrec (fun z : (Expr × ℕ) × Addr => jump z.1.1 z.1.2 z.2) :=
  Primrec.option_bind pr_residual (.mk (pr_resolve.comp ((snd.comp fst).pair
    (Primrec.nat_sub.comp (fst.comp snd) (const 1)))))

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
end
end R5TRNest
