import R5NewSyntaxRules
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5600
namespace R5NewSyntax
open GapStudy.ThreeSort GapStudy.Refutation R5NewStation
namespace FO
set_option linter.unusedSimpArgs false
variable {M : Model} {D : Table} (C : Chart M D)

variable (q : Arithmetic.Primitive.Presented)

open OneY.PairPTO.ACA

def indices : ℕ × ℕ := (indexOf q.domain_code,indexOf q.relation_code)

def laws (codes : ℕ × ℕ) (i j k : ℕ) (p : Gate) (l : Low) : List P := [
  rule_worlds,
  rule_names,
  rule_bottom,
  rule_drop i j,
  rule_readN i,
  rule_readR i,
  rule_readF i,
  rule_readMap i,
  rule_mapN,
  rule_mapR,
  rule_mapF,
  rule_keepM,
  rule_keepU,
  rule_eq i j,
  rule_rel k i j,
  rule_mem i j,
  rule_elem i j,
  rule_mark i j,
  rule_newN i,
  rule_newR i,
  rule_keepO i,
  rule_keepV p,
  rule_prepare i j,
  rule_makeN l i,
  rule_makeR k l i,
  rule_gate p i,
  rule_duelN l i,
  rule_duelR k l i,
  rule_through i,
  rule_pass,
  rule_back i,
  rule_zero,
  rule_succ,
  rule_domain codes.1,
  rule_relation codes.2,
  rule_numbers i]

def Valid (d : M.U) := ∀ i j k p l, ∀ a ∈ laws (indices q) i j k p l, complete d a

theorem valid_of_base (h : D.Base q) : Valid q C.d := by
  intro i j k p l
  simp only [laws,List.forall_mem_cons]
  refine ⟨(spec_worlds C).mpr ?_,
    (spec_names C).mpr ?_,
    (spec_bottom C).mpr ?_,
    (spec_drop C i j).mpr ?_,
    (spec_readN C i).mpr ?_,
    (spec_readR C i).mpr ?_,
    (spec_readF C i).mpr ?_,
    (spec_readMap C i).mpr ?_,
    (spec_mapN C).mpr ?_,
    (spec_mapR C).mpr ?_,
    (spec_mapF C).mpr ?_,
    (spec_keepM C).mpr ?_,
    (spec_keepU C).mpr ?_,
    (spec_eq C i j).mpr ?_,
    (spec_rel C k i j).mpr ?_,
    (spec_mem C i j).mpr ?_,
    (spec_elem C i j).mpr ?_,
    (spec_mark C i j).mpr ?_,
    (spec_newN C i).mpr ?_,
    (spec_newR C i).mpr ?_,
    (spec_keepO C i).mpr ?_,
    (spec_keepV C p).mpr ?_,
    (spec_prepare C i j).mpr ?_,
    (spec_makeN C l i).mpr ?_,
    (spec_makeR C k l i).mpr ?_,
    (spec_gate C p i).mpr ?_,
    (spec_duelN C l i).mpr ?_,
    (spec_duelR C k l i).mpr ?_,
    (spec_through C i).mpr ?_,
    (spec_pass C).mpr ?_,
    (spec_back C i).mpr ?_,
    (spec_zero C).mpr ?_,
    (spec_succ C).mpr ?_,
    (spec_domain C q).mpr ?_,
    (spec_relation C q).mpr ?_,
    (spec_numbers C i h.toRules).mpr ?_,by simp⟩
  · exact h.worlds
  · exact h.names
  · exact h.bottom
  · exact fun _ e b => h.drop e b
  · exact fun w a n => (vec_eq _ _).mp (h.readN a n) i
  · exact fun w a x => (vec_eq _ _).mp (h.readR a x) i
  · exact fun w a y => (vec_eq _ _).mp (h.readF a y) i
  · exact fun w v f a => (vec_eq _ _).mp (h.readMap f a) i
  · exact fun _ _ => h.mapN
  · exact fun _ _ => h.mapR
  · exact fun _ _ => h.mapF
  · exact fun _ _ f _ _ => h.keepM f
  · exact fun _ _ f _ _ => h.keepU f
  · exact fun _ => h.eq i j
  · exact fun _ => h.rel k i j
  · exact fun _ => h.mem i j
  · exact fun _ => h.elem i j
  · exact fun _ _ _ => h.mark
  · exact fun _ _ _ => h.newN
  · exact fun _ _ _ => h.newR
  · exact fun _ _ f _ _ => h.keepO f
  · exact fun _ _ f _ _ => h.keepV f
  · exact fun _ => h.prepare i j
  · exact fun _ => h.makeN l i
  · exact fun _ => h.makeR k l i
  · exact fun _ t a e o => duel_all.mp (h.gate p t a e o) i
  · exact fun _ x a e => duel_all.mp (h.duelN l x a e) i
  · exact fun _ y a e => duel_all.mp (h.duelR k l y a e) i
  · exact fun _ => h.through i
  · exact fun _ _ => h.pass
  · exact h.back i
  · exact h.zero
  · exact h.succ
  · exact fun _ _ => h.domain
  · exact fun _ _ => h.relation
  · exact fun _ _ => h.numbers i _

include C in
theorem base_of_valid (v : Valid q C.d) : D.Base q := by
  have rworlds :=
    (spec_worlds C).mp (v 0 0 0 (.eq 0 0) (.eq 0 0) (rule_worlds) (by simp [laws]))
  have rnames :=
    (spec_names C).mp (v 0 0 0 (.eq 0 0) (.eq 0 0) (rule_names) (by simp [laws]))
  have rbottom :=
    (spec_bottom C).mp (v 0 0 0 (.eq 0 0) (.eq 0 0) (rule_bottom) (by simp [laws]))
  have rdrop (i : ℕ) (j : ℕ) :=
    (spec_drop C i j).mp (v i j 0 (.eq 0 0) (.eq 0 0) (rule_drop i j) (by simp [laws]))
  have rreadN (i : ℕ) :=
    (spec_readN C i).mp (v i 0 0 (.eq 0 0) (.eq 0 0) (rule_readN i) (by simp [laws]))
  have rreadR (i : ℕ) :=
    (spec_readR C i).mp (v i 0 0 (.eq 0 0) (.eq 0 0) (rule_readR i) (by simp [laws]))
  have rreadF (i : ℕ) :=
    (spec_readF C i).mp (v i 0 0 (.eq 0 0) (.eq 0 0) (rule_readF i) (by simp [laws]))
  have rreadMap (i : ℕ) :=
    (spec_readMap C i).mp (v i 0 0 (.eq 0 0) (.eq 0 0) (rule_readMap i) (by simp [laws]))
  have rmapN :=
    (spec_mapN C).mp (v 0 0 0 (.eq 0 0) (.eq 0 0) (rule_mapN) (by simp [laws]))
  have rmapR :=
    (spec_mapR C).mp (v 0 0 0 (.eq 0 0) (.eq 0 0) (rule_mapR) (by simp [laws]))
  have rmapF :=
    (spec_mapF C).mp (v 0 0 0 (.eq 0 0) (.eq 0 0) (rule_mapF) (by simp [laws]))
  have rkeepM :=
    (spec_keepM C).mp (v 0 0 0 (.eq 0 0) (.eq 0 0) (rule_keepM) (by simp [laws]))
  have rkeepU :=
    (spec_keepU C).mp (v 0 0 0 (.eq 0 0) (.eq 0 0) (rule_keepU) (by simp [laws]))
  have req (i : ℕ) (j : ℕ) :=
    (spec_eq C i j).mp (v i j 0 (.eq 0 0) (.eq 0 0) (rule_eq i j) (by simp [laws]))
  have rrel (k : ℕ) (i : ℕ) (j : ℕ) :=
    (spec_rel C k i j).mp (v i j k (.eq 0 0) (.eq 0 0) (rule_rel k i j) (by simp [laws]))
  have rmem (i : ℕ) (j : ℕ) :=
    (spec_mem C i j).mp (v i j 0 (.eq 0 0) (.eq 0 0) (rule_mem i j) (by simp [laws]))
  have relem (i : ℕ) (j : ℕ) :=
    (spec_elem C i j).mp (v i j 0 (.eq 0 0) (.eq 0 0) (rule_elem i j) (by simp [laws]))
  have rmark (i : ℕ) (j : ℕ) :=
    (spec_mark C i j).mp (v i j 0 (.eq 0 0) (.eq 0 0) (rule_mark i j) (by simp [laws]))
  have rnewN (i : ℕ) :=
    (spec_newN C i).mp (v i 0 0 (.eq 0 0) (.eq 0 0) (rule_newN i) (by simp [laws]))
  have rnewR (i : ℕ) :=
    (spec_newR C i).mp (v i 0 0 (.eq 0 0) (.eq 0 0) (rule_newR i) (by simp [laws]))
  have rkeepO (i : ℕ) :=
    (spec_keepO C i).mp (v i 0 0 (.eq 0 0) (.eq 0 0) (rule_keepO i) (by simp [laws]))
  have rkeepV (p : Gate) :=
    (spec_keepV C p).mp (v 0 0 0 p (.eq 0 0) (rule_keepV p) (by simp [laws]))
  have rprepare (i : ℕ) (j : ℕ) :=
    (spec_prepare C i j).mp (v i j 0 (.eq 0 0) (.eq 0 0) (rule_prepare i j) (by simp [laws]))
  have rmakeN (l : Low) (i : ℕ) :=
    (spec_makeN C l i).mp (v i 0 0 (.eq 0 0) l (rule_makeN l i) (by simp [laws]))
  have rmakeR (k : ℕ) (l : Low) (i : ℕ) :=
    (spec_makeR C k l i).mp (v i 0 k (.eq 0 0) l (rule_makeR k l i) (by simp [laws]))
  have rgate (p : Gate) (i : ℕ) :=
    (spec_gate C p i).mp (v i 0 0 p (.eq 0 0) (rule_gate p i) (by simp [laws]))
  have rduelN (l : Low) (i : ℕ) :=
    (spec_duelN C l i).mp (v i 0 0 (.eq 0 0) l (rule_duelN l i) (by simp [laws]))
  have rduelR (k : ℕ) (l : Low) (i : ℕ) :=
    (spec_duelR C k l i).mp (v i 0 k (.eq 0 0) l (rule_duelR k l i) (by simp [laws]))
  have rthrough (i : ℕ) :=
    (spec_through C i).mp (v i 0 0 (.eq 0 0) (.eq 0 0) (rule_through i) (by simp [laws]))
  have rpass :=
    (spec_pass C).mp (v 0 0 0 (.eq 0 0) (.eq 0 0) (rule_pass) (by simp [laws]))
  have rback (i : ℕ) :=
    (spec_back C i).mp (v i 0 0 (.eq 0 0) (.eq 0 0) (rule_back i) (by simp [laws]))
  have rzero :=
    (spec_zero C).mp (v 0 0 0 (.eq 0 0) (.eq 0 0) (rule_zero) (by simp [laws]))
  have rsucc :=
    (spec_succ C).mp (v 0 0 0 (.eq 0 0) (.eq 0 0) (rule_succ) (by simp [laws]))
  have rdomain :=
    (spec_domain C q).mp (v 0 0 0 (.eq 0 0) (.eq 0 0) (rule_domain (indices q).1) (by simp [laws]))
  have rrelation :=
    (spec_relation C q).mp (v 0 0 0 (.eq 0 0) (.eq 0 0) (rule_relation (indices q).2) (by simp [laws]))
  have h : D.Rules := {
    worlds := rworlds
    names := rnames
    bottom := rbottom
    drop := fun {i j w} => rdrop i j w
    readN := fun {w} a n => (vec_eq _ _).mpr (fun i => rreadN i w a n)
    readR := fun {w} a x => (vec_eq _ _).mpr (fun i => rreadR i w a x)
    readF := fun {w} a y => (vec_eq _ _).mpr (fun i => rreadF i w a y)
    readMap := fun {w v} f a => (vec_eq _ _).mpr (fun i => rreadMap i w v f a)
    mapN := fun {w v} => rmapN w v
    mapR := fun {w v} => rmapR w v
    mapF := fun {w v} => rmapF w v
    keepM := fun {w v} f {n x} => rkeepM w v f n x
    keepU := fun {w v} f {x y} => rkeepU w v f x y
    eq := fun {w} i j => req i j w
    rel := fun {w} k i j => rrel k i j w
    mem := fun {w} i j => rmem i j w
    elem := fun {w} i j => relem i j w
    mark := fun {w i j t a} => rmark i j w t a
    newN := fun {w i t a} => rnewN i w t a
    newR := fun {w i t a} => rnewR i w t a
    keepO := fun {w v} f {i t a} => rkeepO i w v f t a
    keepV := fun {w v} f {i t a} => rkeepV i w v f t a
    prepare := fun i j {w} => rprepare i j w
    makeN := fun l i {w} => rmakeN l i w
    makeR := fun k l i {w} => rmakeR k l i w
    gate := fun p {w} t a e o => duel_all.mpr fun i => rgate p i w t a e o
    duelN := fun l {w} x a e => duel_all.mpr fun i => rduelN l i w x a e
    duelR := fun k l {w} y a e => duel_all.mpr fun i => rduelR k l i w y a e
    through := fun i {w} => rthrough i w
    pass := fun {w v} => rpass w v
    back := rback
  }
  have rnumbers (i : ℕ) :=
    (spec_numbers C i h).mp (v i 0 0 (.eq 0 0) (.eq 0 0) (rule_numbers i) (by simp [laws]))
  exact {
    toRules := h
    zero := rzero
    succ := rsucc
    domain := fun {w n} => rdomain w n
    relation := fun {n j} => rrelation n j
    numbers := by
      intro i a
      obtain ⟨w⟩ := h.worlds
      obtain ⟨z,e⟩ := realizePrefix h w (width (arith i)) a
      exact (depends (D:=D) _ _ _ e).mp (rnumbers i w z)
  }
end FO
end R5NewSyntax
