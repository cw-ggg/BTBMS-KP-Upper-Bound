import R5TRPropagateRows
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5TRPropagate.Table
open OneY.PairPTO.ACA GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5TRClock R5TRTrack R5TRAlignment R5UpperSeeds
noncomputable section
variable {M : Model} {G : Ground M} [LinearOrder M.N] [Zero M.N]
    {R : RawModel M.pred} {m : ℕ} {path : R5TRClock.Path m G} {f : Frame path R}
    {T : Table G} {s t x y b : M.R} {n : M.N}

theorem single {j p H q K : M.N} (a : T.head R x j p H) (c : T.head R x j q K) :
    p = q ∧ H = K := by
  have e := R.succ_injective (Eq.trans (Eq.symm a) c)
  exact ⟨by simpa only [R.left_pair] using congrArg R.left e,
    by simpa only [R.right_pair] using congrArg R.right e⟩

theorem read (h : Letters f T) {j : M.N} (a : T.tag R x j T.α) :
    ∃ p H, T.head R x j p H ∧ T.nameAt x p T.α :=
  a.resolve_left fun v => h.genuine v.2.symm

theorem unique (h : Letters f T) {j : M.N} {c : M.R}
    (a : T.tag R x j b) (v : T.tag R x j c) : b = c := by
  have ne (k : M.N) : R.S k ≠ R.zero := by rw [R.s,R.z]; exact ne_of_gt ((R.M.zero k).trans_lt (R.M.lt_next k))
  rcases a with ⟨z,rfl⟩|⟨p,H,d,w⟩ <;> rcases v with ⟨u,rfl⟩|⟨q,K,e,k⟩
  · rfl
  · exact (ne _ (Eq.trans (Eq.symm e) z)).elim
  · exact (ne _ (Eq.trans (Eq.symm d) u)).elim
  obtain ⟨rfl,_⟩ := single d e
  exact h.same _ _ _ _ w k

def front (T : Table G) (R : RawModel M.pred) (n : M.N) (x : M.R) := T.pos R (some n) x

theorem advance (facts : Facts M) (h : Letters f T) (d : M.upper x T.domain)
    (a : T.tag R x (front T R n x) T.α) (v : T.tag R x (front T R (R.S n) x) b) :
    (b = T.α ∨ T.names.lt b T.α) ∧
    ((∃ p, T.head R x (front T R n x) p R.zero ∧ T.nameAt x p T.α ∧
      front T R (R.S n) x = R.S (front T R n x) ∧
      (T.names.lt b T.α ∨ (b = T.α ∧ T.head R x (front T R (R.S n) x) p R.zero))) ∨
     ∃ p H, T.head R x (front T R n x) p H ∧ T.nameAt x p T.α ∧ H ≠ R.zero ∧
       front T R (R.S n) x = front T R n x) := by
  obtain ⟨p,H,e,u⟩ := read h a
  rcases step R facts (c:=T.columns x) (n:=R.S n) e with ⟨rfl,l⟩|⟨r,l⟩
  · change front T R (R.S n) x = R.S (front T R n x) at l
    rw [l] at v ⊢
    have k := moveParent facts h d e u v
    exact ⟨k.symm.imp_left And.left,.inl ⟨p,e,u,rfl,k⟩⟩
  change front T R (R.S n) x = front T R n x at l
  rw [l] at v ⊢
  exact ⟨.inl (unique h v a),.inr ⟨p,H,e,u,r,rfl⟩⟩

theorem compareStep (facts : Facts M) (h : Letters f T) {c : M.R}
    (d : M.upper x T.domain) (e : M.upper y T.domain)
    (a : T.tag R x (front T R n x) T.α) (z : T.tag R y (front T R n y) T.α)
    (v : T.tag R x (front T R (R.S n) x) b) (w : T.tag R y (front T R (R.S n) y) c)
    (l : T.lt y (front T R n y) x (front T R n x)) :
    T.lt y (front T R (R.S n) y) x (front T R (R.S n) x) := by
  rcases (advance facts h d a v).2 with ⟨p,g,i,k,_⟩ | ⟨p,H,g,i,r,k⟩ <;>
    rcases (advance facts h e z w).2 with ⟨q,u,j,t,s⟩|⟨q,J,u,j,m',t⟩
  · rw [k,t]; exact ((h.naked _ _ _ _ _ _ _ e d u g j i).mp l).resolve_left (fun v => v rfl) |>.2
  · exact (h.asymm _ _ _ _ e d l ((h.naked _ _ _ _ _ _ _ d e g u i j).mpr (.inl m'))).elim
  · rw [k]
    rcases s with f' | ⟨_,b'⟩
    · exact h.priority _ _ _ _ _ _ e d w a f'
    exact (h.naked _ _ _ _ _ _ _ e d b' g j i).mpr (.inl r)
  rw [k,t]; exact l

end
end R5TRPropagate.Table
