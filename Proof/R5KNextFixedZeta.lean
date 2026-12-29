import R5KNextFixedWrap
set_option autoImplicit false
noncomputable section
namespace R5KNextFixed.Trace
open R5KLowerRestart.Inner R5KVarySeed Ordinal
open R5KFairLevels (O)
open R5KFairSpan (Letters head trace times trace_append splitLast Tall tower)
open Strip (E normalE)
variable {k a n : ℕ} {x y : Letters} {α : O}

theorem climb (h : ∀ k, Flex (plane k x) (Z α)) (k a : ℕ) :
    Flex (plane k (x ++ [a])) (Z (Order.succ α)) := by
  apply Flex.lim (limitZ _) (fun n => E^[(x.length+2)*(n+1)] (Order.succ (Z α)))
  · intro y l
    rw [Z,deriv_succ] at l
    obtain ⟨n,b⟩ := lt_nfp_iff.mp l
    have mo := normalE.strictMono.monotone.monotone_iterate_of_le_map
      (normalE.strictMono.id_le (Order.succ (Z α)))
    exact ⟨n,b.trans_le (mo ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))))⟩
  intro n
  exact amplify (covers h (n+1) k _ le_rfl)

theorem start (k a : ℕ) (x : Letters) : Flex (plane k (a :: x)) (Z a) := by
  apply Flex.via _ (series a k)
  refine ⟨0,?_⟩
  rintro d _ i U W c t len pt le cl ⟨rfl,p,tr⟩ g
  obtain ⟨A,T,rfl,e⟩ := R5KFairSpan.first (a:=d+a+1) (l:=lit d x) tr
  rw [← List.singleton_append,← List.append_assoc] at g ⊢
  have h := erase g (by simp; omega)
  obtain ⟨D,v⟩ := Strip.raw h (by omega)
  rw [e,len,Nat.add_sub_cancel] at v
  exact ⟨[A],⟨rfl,by omega,D,by rw [v]⟩,h,prefix_le i (by simp) _⟩

/-- 任意首头下降证明，带一个相对锚头，统一升为 ζ 枚举。 -/
theorem enumerate (h : Tall x α) (a k : ℕ) : Flex (plane k (a::x)) (Z (a+α)) := by
  induction h generalizing k with
  | zero => rw [add_zero]; exact start _ _ _
  | @via x y b s _ ih => exact .via (move (s.left [a])) (ih k)
  | @up x y b s _ ih =>
    rw [show (a : O) + Order.succ b = Order.succ ((a : O)+b) from (add_assoc _ _ 1).symm]
    exact reserve (s.left [a]) (climb ih k)
  | @lim x b l f cf _ ih =>
    refine .lim (limitZ _) (fun n => Z (a + f n)) ?_ (fun n => ih n k)
    intro y lt
    have norm := normalZ.comp (isNormal_add_right (a : O))
    obtain ⟨z,m,r⟩ := (norm.lt_iff_exists_lt l).mp lt
    obtain ⟨n,b⟩ := cf z m
    exact ⟨n,r.trans (norm.strictMono b)⟩

/-- 取相对字母 i+4；常字串的旧高度仅用作 ζ 的下标。 -/
def entry (n : ℕ) := Z (3 + tower 3 ((n+1 : ℕ) : O))
def bound := Z (3 + tower 3 omega0)

theorem base (n k : ℕ) : Flex (plane k (List.replicate (n+2) 3)) (entry n) := by
  rw [List.replicate_succ]
  simpa [entry] using enumerate (R5KFairSpan.tall 3 n) 3 k

#print axioms enumerate
#print axioms base
end R5KNextFixed.Trace
