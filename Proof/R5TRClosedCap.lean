import R5TRAssemblyFirst
import R5TRLastWordBody
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace R5TRClosed
open BTBMS BTBMS.Scan BTBMS.Closure
variable {E : Forest} {l r t : ℕ}

abbrev top (i : ℕ) : ColAddr := ⟨[],i⟩

theorem numTop (i) : (top i).num 0 = i := by simp [ColAddr.num]

theorem resolveTop (h : l < r) : (top r).resolve 0 l = some (top l) :=
  (ColAddr.resolve_spec ..).mpr ⟨.inr ⟨rfl,h⟩,numTop _⟩

theorem topCol (E : Forest) (i) : E.colAt (top i) = E.cols[i]? := rfl

def Filled (E : Forest) (l r : ℕ) := ∀ i, l < i → i < r → ∃ p, (parents E (top i))[0]? = some p

/-- An empty column stops every path, for every query and key system. -/
theorem emptyBarrier (v : InL E) (z : E.cols[l]? = some []) {c : ColAddr}
    (seen : c.resolve 0 l = some (top l)) {k p : ℕ} (a : (parents E c)[k]? = some p) : l ≤ p := by
  suffices ∀ n, c.num 0 < n → l ≤ p from this _ (Nat.lt_succ_self _)
  intro n
  induction n generalizing c k p with
  | zero => intro h; omega
  | succ n ih =>
    intro h
    have stays {x y W} (start : l ≤ x) (route : Path E (actualKeys E) c W x y) : l ≤ y := by
      induction route with
      | refl => exact start
      | @tail x y _ edge old =>
        obtain ⟨o,g,e⟩ := edge
        rw [Scan.resp_eq_parents] at e
        rcases old.eq_or_lt with eq|lt
        · rw [←eq,seen] at g
          cases g
          simp [parents,topCol,z] at e
        exact ih ((ColAddr.resolve_of_resolve_lt g lt).trans seen) e
          (by rw [ColAddr.resolve_num g]; exact Nat.lt_of_lt_of_le (ColAddr.resolve_lt g) (Nat.le_of_lt_succ h))
    induction k generalizing p with
    | zero => exact stays (Nat.le_sub_one_of_lt (ColAddr.resolve_lt seen)) (v.2.2.2.1 c (mem_colAddrs_of_parents a) _ _ a)
    | succ k prev =>
      have route := v.2.2.2.1 c (mem_colAddrs_of_parents a) _ _ a
      have lim := Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp a).choose
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,List.getElem?_eq_getElem lim,Option.getD_some] at route
      exact stays (prev (List.getElem?_eq_getElem lim)) route
theorem anyKeys {c : ColAddr} {s t : ℕ} {ks ks' : KeySys} (h : Path E ks c [] s t) :
    Path E ks' c [] s t := by
  induction h with
  | refl => exact .refl
  | tail _ a ih =>
    obtain ⟨o,b,d⟩ := a
    rw [Scan.resp_eq_parents,cursor_nil_right] at d
    exact ih.tail ⟨o,b,by rw [Scan.resp_eq_parents,cursor_nil_right]; exact d⟩

theorem pathRoot (v : InL E) (z : E.cols[l]? = some []) (fill : Filled E l r)
    (low : l ≤ t) (high : t < r) {ks : KeySys} : Path E ks (top r) [] t l := by
  induction t,low using Nat.le_induction with
  | base => exact .refl
  | succ t lower ih =>
    obtain ⟨p,g⟩ := fill (t+1) (by omega) high
    have route := v.2.2.2.1 _ (mem_colAddrs_of_parents g) _ _ g
    rw [cutQuery_zero,if_pos rfl,numTop,Nat.add_one_sub_one] at route
    have reach := (path_congr_stack v.1 (fun _ h => ColAddr.resolve_of_resolve_lt (resolveTop high) h)
      (Nat.lt_succ_self t)).mp route
    exact Relation.ReflTransGen.head ⟨_,resolveTop high,by rw [Scan.resp_eq_parents,cursor_nil_right]; exact g⟩
      (path_functional v.1 (anyKeys reach) (ih (by omega)) (emptyBarrier v z (resolveTop (by omega)) g))

theorem rise (next : E.cols[r]? = some []) (l : ℕ) : IsUpward E (top r) 0 l := by
  rw [IsUpward,topCol,next]; simp

theorem success (std : IsStd E) (u : l < r) (z : E.cols[l]? = some [])
    (next : E.cols[r]? = some []) (fill : Filled E l r) :
    Success (litCap E (top r) 0 l) (localSuffix E (top r)) := by
  have v := std_inL std
  have mem := (Tree.mem_colAddrs_iff E (top r)).mpr (by rw [topCol,next]; rfl)
  apply cap_completion v (std_condP std) (cof_of_KS v (KS_std std)) _ _ _ (rise next l)
  · exact condV_litCap_D7 v.1 mem (Nat.zero_le _) (ColAddr.resolve_lt (resolveTop u))
  · apply condI_litCap_D7 v.2.1 mem (Nat.zero_le _)
    simp
  apply condAK_litCap_D7 v (rise next l)
  rw [cutQuery_zero,cutStart,if_pos rfl,numTop]
  exact pathRoot v z fill (by omega) (by omega)

end R5TRClosed
