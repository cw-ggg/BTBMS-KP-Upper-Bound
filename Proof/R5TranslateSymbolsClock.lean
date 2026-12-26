import OneYTruth.ACA.RawBridge

/-! 在标准数上为无搜索程序构造一个原始递归的充分燃料。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5TranslateSymbols
open OneY.PairPTO OneY.PairPTO.ACA Calibration Primrec
open Nat.Partrec (Code)
noncomputable section

def Timed (c : Code) := ∃ v : ℕ → ℕ × ℕ, Primrec v ∧
    ∀ x, Code.evaln (v x).2 c x = some (v x).1

private theorem later {c : Code} {x t k y : ℕ} (h : Code.evaln t c x = some y) (l : t ≤ k) :
    Code.evaln k c x = some y := Code.evaln_mono l h

private def base (a : ℕ → ℕ × ℕ) (z : ℕ) := ((a z).1,Nat.pair z 0 + (a z).2 + 1)
private def step (b : ℕ → ℕ × ℕ) (z : ℕ) (p : ℕ × ℕ × ℕ) :=
  let w := b (Nat.pair z (Nat.pair p.1 p.2.1))
  (w.1, Nat.pair z (p.1+1) + p.2.2 + w.2 + 1)

private theorem rec_clock {a b : ℕ → ℕ × ℕ} {c d : Code} (p : Primrec a) (q : Primrec b)
    (u : ∀ x, Code.evaln (a x).2 c x = some (a x).1)
    (w : ∀ x, Code.evaln (b x).2 d x = some (b x).1) : Timed (.prec c d) := by
    have h : Primrec (base a) := (fst.comp p).pair (succ.comp (nat_add.comp
      (Primrec₂.natPair.comp Primrec.id (const 0)) (snd.comp p)))
    have i : Primrec₂ (step b) := by
      have v : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => b (Nat.pair z.1 (Nat.pair z.2.1 z.2.2.1))) :=
        q.comp (Primrec₂.natPair.comp fst (Primrec₂.natPair.comp (fst.comp snd) (fst.comp (snd.comp snd))))
      exact .mk ((fst.comp v).pair (succ.comp (nat_add.comp (nat_add.comp
        (Primrec₂.natPair.comp fst (succ.comp (fst.comp snd))) (snd.comp (snd.comp snd))) (snd.comp v))))
    let f : ℕ → ℕ → ℕ × ℕ := fun z n => Nat.rec (base a z) (fun j r => step b z (j,r)) n
    refine ⟨Nat.unpaired f,(nat_rec h i).comp (fst.comp unpair) (snd.comp unpair),?_⟩
    intro x
    obtain ⟨z,n,rfl⟩ : ∃ z n, Nat.pair z n = x := ⟨_,_,Nat.pair_unpair _⟩
    simp only [Nat.unpaired,Nat.unpair_pair]
    induction n with
    | zero =>
      let t := Nat.pair z 0 + (a z).2
      change Code.evaln (t+1) (.prec c d) (Nat.pair z 0) = some (a z).1
      rw [Code.evaln]
      have l : Nat.pair z 0 ≤ t := by unfold t; omega
      simp [l,Nat.unpaired,later (u z) (show (a z).2 ≤ t+1 by unfold t; omega)]
    | succ n ih =>
      let y := Nat.pair z (Nat.pair n (f z n).1)
      let t := Nat.pair z (n+1) + (f z n).2 + (b y).2
      change Code.evaln (t+1) (.prec c d) (Nat.pair z (n+1)) = some (b y).1
      rw [Code.evaln]
      have l : Nat.pair z (n+1) ≤ t := by unfold t; omega
      have r := later ih (show (f z n).2 ≤ t by unfold t; omega)
      have s := later (w y) (show (b y).2 ≤ t+1 by unfold t; omega)
      simp [l,Nat.unpaired,r]
      exact s

theorem timed (c : Code) (h : NoSearch c) : Timed c := by
  induction c with
  | zero => exact ⟨fun n => (0,n+1),(const 0).pair succ,fun x => by rw [Code.evaln]; simp⟩
  | succ => exact ⟨fun n => (n+1,n+1),succ.pair succ,fun x => by rw [Code.evaln]; simp⟩
  | left => exact ⟨fun n => (n.unpair.1,n+1),(fst.comp unpair).pair succ,
      fun x => by rw [Code.evaln]; simp⟩
  | right => exact ⟨fun n => (n.unpair.2,n+1),(snd.comp unpair).pair succ,
      fun x => by rw [Code.evaln]; simp⟩
  | pair c d hc hd =>
    obtain ⟨a,p,u⟩ := hc h.1
    obtain ⟨b,q,w⟩ := hd h.2
    refine ⟨fun n => (Nat.pair (a n).1 (b n).1,n+(a n).2+(b n).2+1),
      (Primrec₂.natPair.comp (fst.comp p) (fst.comp q)).pair
        (succ.comp (nat_add.comp (nat_add.comp Primrec.id (snd.comp p)) (snd.comp q))),?_⟩
    intro x
    let t := x+(a x).2+(b x).2
    change Code.evaln (t+1) (.pair c d) x = _
    rw [Code.evaln]
    simp [show x ≤ t by unfold t; omega,later (u x) (show (a x).2 ≤ t+1 by unfold t; omega),
      later (w x) (show (b x).2 ≤ t+1 by unfold t; omega)]
  | comp c d hc hd =>
    obtain ⟨a,p,u⟩ := hc h.1
    obtain ⟨b,q,w⟩ := hd h.2
    have z := p.comp (fst.comp q)
    refine ⟨fun n => ((a (b n).1).1,n+(a (b n).1).2+(b n).2+1),
      (fst.comp z).pair (succ.comp (nat_add.comp
        (nat_add.comp Primrec.id (snd.comp z)) (snd.comp q))),?_⟩
    intro x
    let t := x+(a (b x).1).2+(b x).2
    change Code.evaln (t+1) (.comp c d) x = _
    rw [Code.evaln]
    simp [show x ≤ t by unfold t; omega,later (w x) (show (b x).2 ≤ t+1 by unfold t; omega),
      later (u (b x).1) (show (a (b x).1).2 ≤ t+1 by unfold t; omega)]
  | prec c d hc hd =>
    obtain ⟨_,p,u⟩ := hc h.1
    obtain ⟨_,q,w⟩ := hd h.2
    exact rec_clock p q u w
  | rfind' => exact h.elim

end
end R5TranslateSymbols
