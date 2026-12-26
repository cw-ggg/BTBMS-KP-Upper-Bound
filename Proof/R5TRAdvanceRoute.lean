import R5TRAdvanceNative
set_option autoImplicit false
set_option maxHeartbeats 4500000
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
open BTBMS BTBMS.Scan
open R5TRNest (res sees)

theorem path_walk {E : Forest} (v : InL E) {t a b : Addr} {n p q : ℕ}
    (e : Scan.Path E (actualKeys E) (address t) (cutQuery (actualKeys E (address t)) n) p q)
    (h : resolve t p = some a) (g : resolve t q = some b) :
    ∃ r, walk (enc E) (encode (t,n)) a r = some b := by
  induction e generalizing b with
  | refl => rw [h] at g; cases g; exact ⟨0,rfl⟩
  | @tail i j e z ih =>
    have l := edge_lt v.1 z
    obtain ⟨o,e',d⟩ := z
    have z : resolve t i = some (tuple o) := congrArg (Option.map tuple) e'
    obtain ⟨r,u⟩ := ih z
    refine ⟨r+1,?_⟩
    rw [walk,Function.iterate_succ_apply',←walk,u]
    change jump (enc E) (encode (t,n)) (tuple o) = _
    have a_le : number (tuple o) ≤ number t := (ColAddr.resolve_num e').le.trans (ColAddr.resolve_lt e').le
    rw [jump_eq (a:=tuple o) a_le d]
    exact res.mpr ((ColAddr.resolve_of_resolve_lt e' l).trans (res.mp g))

theorem advance {E : Forest} (v : InL E) {t a b : Addr} {n : ℕ} {c : TBMS.Native.Column}
    {H J : Expr} (col : column (enc E) t = some c)
    (h : slot (enc E) (t,n) = some (number a + 1,H))
    (g : slot (enc E) (t,n+1) = some (number b + 1,J))
    (p : resolve t (number a) = some a) (q : resolve t (number b) = some b) :
    ∃ r, walk (enc E) (encode (t,n+1)) a r = some b := by
  rw [column_enc,Option.map_eq_some_iff] at col
  obtain ⟨l,u,rfl⟩ := col
  simp only [slot,column_enc,u,Option.map_some,Option.bind_some,R4Validity.entries,
    List.getElem?_map,Option.map_eq_some_iff] at h g
  obtain ⟨⟨i,K⟩,r,e⟩ := h
  obtain ⟨⟨j,L⟩,s,d⟩ := g
  have e' : i = number a := Nat.succ.inj (congrArg Prod.fst e)
  have d' : j = number b := Nat.succ.inj (congrArg Prod.fst d)
  subst i j
  have y := v.2.2.2.1 (address t) ((Tree.mem_colAddrs_iff _ _).mpr (by rw [u]; rfl)) (n+1)
    (number b) (by simp [parents,u,s])
  simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,parents,u,Option.getD_some,
    List.getElem?_map,r,Option.map_some] at y
  exact path_walk v y p q

open R5UpperKernel (weak_test)
section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)

def runs (x n a r : N) := program pr_walk R (R.pair (R.pair (R.pair x n) a) r)


def RouteTest (x t c n a b H J r : N) :=
  program pr_column R (R.pair x t) = R.S c →
  cell R x t n (R.S (program pr_number R a)) H →
  cell R x t (R.S n) (R.S (program pr_number R b)) J →
  sees R t a → sees R t b → runs R x (R.pair t (R.S n)) a r = R.S b
end

theorem routeStd {E : BTBMS.Forest} (v : BTBMS.Scan.InL E) (t c n a b H J : ℕ) :
    ∃ r, RouteTest U (encode (enc E)) t c n a b H J r := by
  unfold RouteTest sees runs cell
  simp only [program_std,pair_std,prod_std,succ_std,ofNat_encode,ofNat_nat,
    encode_nat,some_iff]
  by_contra! h
  obtain ⟨u,i,j,p,q,_⟩ := h 0
  obtain ⟨r,w⟩ := advance v u i j p q
  have eq : encode (ofNat Addr t, n+1) = Nat.pair t n.succ := by
    change Nat.pair (encode (ofNat Addr t)) (n+1) = _; rw [encode_ofNat]
  rw [eq] at w
  exact (h r).2.2.2.2.2 w

variable {M : Model} [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred}

theorem route (facts : Facts M) {x t c n a b H J : M.N} (valid : Valid R x)
    (col : program pr_column R (R.pair x t) = R.S c)
    (h : cell R x t n (R.S (program pr_number R a)) H)
    (g : cell R x t (R.S n) (R.S (program pr_number R b)) J)
    (p : sees R t a) (q : sees R t b) : ∃ r, runs R x (R.pair t (R.S n)) a r = R.S b := by
  obtain ⟨y,u,rfl⟩ := valid
  let z := Raw.PR.id.left.left.left.left
  let law := (z.rel z weak_test.1).imp (show Raw.PRPred (fun B w =>
    let i := B.left (B.left (B.left w))
    let j := B.right (B.left (B.left w))
    let k := B.right (B.left w)
    RouteTest B (program state_pr B (B.left i)) (B.right i) (B.left j) (B.right j)
      (B.left (B.left k)) (B.right (B.left k)) (B.left (B.right k)) (B.right (B.right k))
      (B.right w)) from by dsimp only; unfold RouteTest sees runs cell; track_pr)
  obtain ⟨r,o⟩ := transferEx facts R law (by
    intro w
    simp only [lPair,rPair,weak_test.exact]
    by_cases ok : weak (U.left (U.left (U.left w))) (U.left (U.left (U.left w)))
    · obtain ⟨E,_,he,_,_⟩ := ok
      rw [program_std,ofNat_nat,encode_nat,readState he]
      obtain ⟨r,z'⟩ := routeStd (BTBMS.Closure.std_inL ((R4Forest.Histories.represented _).mpr ⟨_,he⟩))
        (U.right (U.left (U.left w))) (U.left (U.right (U.left w))) (U.right (U.right (U.left w)))
        (U.left (U.left (U.right w))) (U.right (U.left (U.right w)))
        (U.left (U.right (U.right w))) (U.right (U.right (U.right w)))
      exact ⟨r,fun _ => z'⟩
    exact ⟨0,fun e => (ok e).elim⟩)
    (R.pair (R.pair (R.pair y t) (R.pair c n)) (R.pair (R.pair a b) (R.pair H J)))
  simp only [R.left_pair,R.right_pair] at o
  exact ⟨r,o u col h g p q⟩
end
end R5TRAdvance.Native
