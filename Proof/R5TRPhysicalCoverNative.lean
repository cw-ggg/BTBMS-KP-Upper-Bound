import R5TRNestWalk
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5TRPhysicalCover
open BTBMS BTBMS.Scan BTBMS.Closure R5TRTrack R5TRNest
open R4Validity (enc)
open R5TRPropagate (zeros)
noncomputable section
variable {E : Forest} {c : ColAddr} {k p : ℕ}

/-- Preserve every edge from the original last parent, using the barrier
at that same prefix for each active container. -/
theorem decorate (h : InL E) (hc : c ∈ E.colAddrs) (hk : k ≤ (parents E c).length)
    (path : Scan.Path E (actualKeys E) c (cutQuery (actualKeys E c) k) (cutStart E c k) p) :
    Scan.Path E (activeKeys_D7 E c) c (cutQuery (actualKeys E c) k) (cutStart E c k) p := by
  induction path with
  | refl => exact .refl
  | @tail i j prev step ih =>
    obtain ⟨o,ho,g⟩ := step
    refine ih.tail ⟨o,ho,?_⟩
    rw [Scan.resp_eq_parents] at g ⊢
    unfold activeKeys_D7
    cases a : o.container c with
    | none => exact g
    | some e =>
      obtain ⟨rfl,cont⟩ := (ColAddr.container_spec _ _ _).mp a
      have mem := mem_entryAddrs_of_contains hc cont
      have len : e.idx < (actualKeys E e.col).length := by
        rw [length_actualKeys]; exact idx_lt_of_mem_entryAddrs mem
      have bar := cut_barrier h.1 h.2.2.2.1 h.2.2.2.2 mem hc cont hk
        (by rw [ColAddr.resolve_num ho]; exact prev)
      rw [boundary_eq_cutQuery] at bar
      have cur := cursor_le_of_lt_cutQuery (cutQuery_noninc _ _) len bar
      dsimp only
      refine Eq.trans (congrArg (fun n => (parents E e.col)[n]?) ?_) g
      refine cursor_eq_of_take_eq (u:=e.idx) ?_ ?_ cur
      · rw [List.take_left' (by simp [len.le])]
      have t := cursor_append_top_D7 _ ((actualKeys E e.col).take e.idx)
        (ne_top_of_mem_cutQuery_D7 E c k)
      exact t.trans (by simp)

/-- Actual coverage and the stronger one-step local kernel comparison. -/
theorem physical (h : IsStd E) (up : IsUpward E c k p) (pos : 0 < k)
    (hk : k ≤ (parents E c).length) (vis : p < c.num 0)
    (path : Scan.Path E (actualKeys E) c (cutQuery (actualKeys E c) k) (cutStart E c k) p) :
    let K := litCap E c k p
    Success K (localSuffix E c) ∧ Covers K E ∧
    ∃ n Y, expand K n = some Y ∧ E < Y ∧
      TBMSY.BTBMS.NER.Raw.fs (enc K) n = some (enc Y) := by
  have hL := std_inL h
  have hc := mem_colAddrs_of_upward up
  have hv := condV_litCap_D7 hL.1 hc hk vis
  have hi := condI_litCap_D7 (p:=p) hL.2.1 hc hk (fun e => (pos.ne' e).elim)
  have ha := condAK_litCap_D7 hL up (decorate hL hc hk path)
  have ok := cap_completion hL (std_condP h) (fun _ => cofinal h) _ _ _ up hv hi ha
  have cov : Covers (litCap E c k p) E := by
    apply (covers_iff_success hL.2.1 up hv hi ?_).mpr ok
    obtain ⟨_,_,_,hr,hd,_⟩ := ok
    intro r er
    rw [Option.some.inj (er.symm.trans hr)]; exact hd
  refine ⟨ok,cov,?_⟩
  obtain ⟨n,Y,out,gt⟩ := cov
  have ord := litCap_ordinary hL.2.1 up hv hi
  rw [expand_eq_paperOp (litCap_ne_empty_E5 up) hv hi] at out
  exact ⟨n,Y,by rwa [expand_eq_paperOp (litCap_ne_empty_E5 up) hv hi],gt,
    by rw [R4Validity.ordinary ord n (by rw [out]; simp),out]; rfl⟩

variable {t a b : Addr} {n r : ℕ}

theorem walkPath (start : resolve t (number a) = some a)
    (w : walk (enc E) n a r = some b) :
    Scan.Path E (actualKeys E) (address t) (query n) (number a) (number b) ∧
    (address t).resolve 0 (number b) = some (address b) := by
  induction r generalizing b with
  | zero => cases w; exact ⟨.refl,res.mp start⟩
  | succ r ih =>
    rw [walk,Function.iterate_succ_apply',←walk] at w
    obtain ⟨d,h,g⟩ := Option.bind_eq_some_iff.mp w
    obtain ⟨⟨q,H⟩,v,u⟩ := Option.bind_eq_some_iff.mp g
    have l := ColAddr.resolve_lt (res.mp u)
    have e := ColAddr.resolve_num (res.mp u)
    obtain ⟨prev,seen⟩ := ih h
    refine ⟨prev.tail ⟨_,seen,?_⟩,?_⟩
    swap
    · change (address t).resolve 0 ((address b).num 0) = _
      rw [e,←ColAddr.resolve_of_resolve_lt seen l]
      exact res.mp u
    unfold residual at v
    rw [column_enc] at v
    cases col : E.colAt (address d) with
    | none => simp [col] at v
    | some row =>
      simp only [col,Option.map_some,Option.bind_some,R4Validity.entries,List.getElem?_map,
        Option.map_eq_some_iff] at v
      obtain ⟨⟨p,J⟩,get,eq⟩ := v
      have num : p+1 = q := congrArg Prod.fst eq
      subst q
      have cur := cursor_query (number d) n row
      unfold R5TRNest.key number at cur
      unfold resp actualKeys
      rw [col,Option.getD_some,cur,R4Validity.entries,get,Option.map_some]
      exact congrArg some e.symm
end
end R5TRPhysicalCover
