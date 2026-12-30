import R5PosOmega
import R5NewPositionGraph
import R5NewClockComplete
import OrdinalBridge.CellRanks

/-! 普通全型的原版图下界、七行禁区及活动行限制。 -/
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
noncomputable section
namespace R5Pos.Graph
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open OrdinalBridge.TbmsLower.Higher.Multi.R5NewPosition
open R5TRExtraComplete (globalWO)
open scoped Ordinal
abbrev total := R5AdmissibleDomain.B globalWO
abbrev ρ := rk globalWO
abbrev fourth := R5KLowerGap.fourth

def newSuffix := suffix.dropLast ++ [2,0,0,0,0] ++ List.replicate 8 1
def M := IBLP.Shift.extra nested 0

theorem address : fromLimit 0 (R5TriLower.stem ++ newSuffix) = M := by cbv

theorem mp : Path D M := address ▸ R5TriLower.via _

theorem price {X : Diagram} (p : Path D (IBLP.Shift.extra X 0)) (ne : X ≠ []) :
    R (IBLP.Shift.extra X 0) = R X * ω := by
  have q := p.trans (Path.append X _)
  let s : Link := ⟨X,0,Nat.zero_le _,(sound030.ofPath q).rows⟩
  exact s.times_omega rfl ne (clean q) (sound030.ofPath p)

theorem over {a : Ordinal.{0}} (p : 0 < a) : a < a * ω := by
  simpa only [mul_one] using mul_lt_mul_of_pos_left Ordinal.one_lt_omega0 p

theorem bounds : R nested < R M ∧ R M = R nested * ω ∧ R M < R U ∧
    R M ≤ ρ fourth * ω ∧ ρ fourth < ρ fourth * ω ∧ ρ fourth * ω < total ∧
    total ≤ R5AdmissibleDomain.sizeS ∧ R5AdmissibleDomain.sizeS < R (op D 2) := by
  letI := globalWO
  obtain ⟨_,_,_,a,b,c,d,_⟩ := result
  have e : ρ R5KLowerGap.tip < ρ fourth := (Ordinal.typein_lt_typein _).mpr R5KLowerGap.star_lt
  have l : R nested < ρ fourth := a.trans (b.trans (c.trans (d.trans e)))
  have pos := rank_pos (sound030.ofPath np) (by decide)
  have eq : R M = R nested * ω := price mp (by decide)
  have u : Path D U := OrdinalBridge.reachable 37 (by decide)
  exact ⟨(over pos).trans_eq eq.symm,eq,(rank_lt_iff mp u).mpr (by decide +kernel),
    eq.trans_le (mul_le_mul_left l.le _),over (pos.trans l),
    times_omega globalWO (Ordinal.typein_lt_type _ fourth),R5NewClock.strict_upper⟩

theorem separation {X : Diagram} (p : Path D (IBLP.Shift.extra X 0)) (ne : X ≠ []) :
    R X < total ↔ R (IBLP.Shift.extra X 0) < total := by
  rw [price p ne]
  exact ⟨times_omega globalWO,fun h => (over (rank_pos (sound030.ofPath (p.trans (Path.append X _))) ne)).trans h⟩

theorem gaps : (R U < total ↔ R (cut 35) < total) ∧ (R P < total ↔ R (cut 17) < total) :=
  ⟨separation (X:=U) (OrdinalBridge.reachable 35 (by decide)) (by decide),
   separation (X:=P) (OrdinalBridge.reachable 17 (by decide)) (by decide)⟩

theorem table (lo : R U < total) :
    ∃! X, Standard X ∧ R X = total ∧ StrictType X total ∧
      ∃! i : ℕ, 1 ≤ i ∧ i ≤ 35 ∧ i ≠ 18 ∧ X.take 7 = cut i ∧
        ((i = 17 ∨ i = 35) → R (cut i) < total) := by
  have hi : total < R (op D 2) := R5NewClock.ordinary_strict
  obtain ⟨X,⟨s,r,t,i,⟨a,b,h⟩,u⟩,_⟩ := rank_cells lo hi
  obtain ⟨l,v⟩ := (rank_index_iff (inside_of_rank s (r.symm ▸ lo) (r.symm ▸ hi)) i a b).mp h
  rw [r] at l v
  have g := gaps.1.mp lo
  have f : i ≠ 36 := by rintro rfl;exact v.not_ge g.le
  have c : R P < R (cut 17) := cut17_eq ▸ over (rank_pos (sound030.ofPath (OrdinalBridge.reachable 19 (by decide))) (by decide))
  have d : i ≠ 18 := by
    rintro rfl
    rw [cut18_eq] at l
    exact v.not_ge (gaps.2.mp (Order.succ_le_iff.mp l)).le
  refine ⟨X,⟨s,r,t,i,⟨a,by omega,d,h,?_⟩,?_⟩,?_⟩
  · rintro (rfl|rfl)
    · exact gaps.2.mp (c.trans_le l)
    exact g
  · rintro j ⟨e,k,_,z,_⟩; exact u _ ⟨e,by omega,z⟩
  rintro Y ⟨a,b,_⟩
  exact (unique_standard_rank lo hi).unique ⟨a,b⟩ ⟨s,r⟩

theorem high {X : Diagram} (p : Path D X) (e : R X = total) : HighRow (active X) := by
  have pos : 0 < total := (rank_pos (sound030.ofPath np) (by decide)).trans
    (bounds.1.trans (bounds.2.2.2.1.trans_lt bounds.2.2.2.2.2.1))
  have nx : X ≠ [] := by intro h;rw [h,rank_empty] at e;exact pos.ne e
  have a := List.length_pos_iff.mpr nx
  have k := clean p X.length a le_rfl
  have s := sound030.ofPath p
  have i := s.indexed _ a le_rfl
  rw [activeLine] at k i
  have src : Source (active X) X.length := ⟨s.rows.top a,i.window,k.1⟩
  have ld : R X.dropLast < total := (step_lt s ⟨nx,0,rfl⟩).trans_eq e
  by_cases z : (active X).pivot = 0
  · have le : 1 < total := by
      have v := rank_pos (sound030.ofPath np) (by decide)
      simpa only [Order.succ_eq_add_one,zero_add] using (Order.succ_le_of_lt v).trans_lt (bounds.1.trans (bounds.2.2.2.1.trans_lt bounds.2.2.2.2.2.1))
    have j : R X.dropLast + 1 < total := principal globalWO ld le
    rw [← Order.succ_eq_add_one,←succ_eq s nx z,e] at j
    exact (lt_irrefl _ j).elim
  by_cases c : 2 ≤ (active X).count
  · exact .inl c
  have one : (active X).count = 1 := by have := src.sh.posCount;omega
  have g : (active X).pivot = (active X).minPt := by rw [Line.pivot,one];rfl
  by_cases hi : 1 < (active X).minPt
  · exact .inr hi
  have v : (active X).minPt = 1 := by omega
  have len : (active X).pts.length = 2 := by rw [src.sh.sum,src.kind.2 one,one]
  have pts : (active X).pts = [1,X.length] := by
    apply List.ext_getElem?
    intro j
    match j with
    | 0 => rw [List.getElem?_eq_getElem (by omega),←(active X).idx];exact congrArg some v
    | 1 => have h := src.sh.last; rw [List.getLast?_eq_getElem?,len] at h; exact h
    | j+2 => rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp)]
  have f : X = IBLP.Shift.extra X.dropLast 0 := by
    have r : active X = ⟨1,[1,X.length],[]⟩ := by
      have h := src.nostar (by omega)
      have j := src.kind.2 one
      generalize active X = b at h j pts ⊢
      cases b; congr
    rw [IBLP.Shift.extra,List.length_dropLast,show X.length-1+1=X.length by omega,if_pos rfl,←r]
    rw [active,List.getLast?_eq_some_getLast nx,Option.getD_some,List.dropLast_append_getLast]
  have nd : X.dropLast ≠ [] := by
    intro h
    have j := src.sh.pivotLt
    have b := congrArg List.length h
    rw [List.length_dropLast,List.length_nil] at b;omega
  have t : Path D (IBLP.Shift.extra X.dropLast 0) := by rwa [←f]
  exact ((separation t nd).mp ld).ne ((congrArg R f.symm).trans e) |>.elim

#print axioms bounds
#print axioms table
#print axioms high
end R5Pos.Graph
