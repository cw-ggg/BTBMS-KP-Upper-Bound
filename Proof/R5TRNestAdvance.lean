import R5TRNestWalk
set_option autoImplicit false
set_option maxHeartbeats 3500000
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
open BTBMS BTBMS.Scan
open R5TRPropagate (zeros)

theorem query_noninc (n : ℕ) : Noninc (query n) := by
  induction n with
  | zero => simp [query,Noninc]
  | succ n ih =>
    rw [query,List.replicate_succ,Noninc,List.pairwise_cons]
    exact ⟨fun _ h => by rw [(List.eq_of_mem_replicate h)],ih⟩

theorem advance {E : Forest} (v : InL E) {t a b : Addr} {n : ℕ} {c : TBMS.Native.Column}
    {H J : Expr} (col : column (enc E) t = some c) (lt : n < zeros c.entries)
    (h : slot (enc E) (t,n) = some (number a + 1,H))
    (g : slot (enc E) (t,n+1) = some (number b + 1,J))
    (p : resolve t (number a) = some a) (q : resolve t (number b) = some b) :
    ∃ r, walk (enc E) (n+1) a r = some b := by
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
  have eq : cutQuery (actualKeys E (address t)) (n+1) = query (n+1) := by
    simp only [cutQuery,actualKeys,u,Option.getD_some]
    exact (congrArg nu (consumed (number t) (n+1) l lt)).trans (nu_of_noninc (query_noninc _))
  rw [eq] at y
  exact path_walk v y p q
end
end R5TRNest
