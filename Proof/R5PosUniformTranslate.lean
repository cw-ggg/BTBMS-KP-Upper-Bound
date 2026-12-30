import R5PosUniformDecode
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
noncomputable section
namespace R5Pos.Translate
open IBLP IBLP.WF030 IBLP.Shift OrdinalBridge
open R5AdmissibleDomain (code value_code)
open R5TriDepth (time past tick gone trace)
open R5TRExtraComplete (globalWO)
open R5Pos.Graph (total ρ)
open R4Validity (enc)
attribute [local instance] R5TriDepth.clock globalWO

/-- 用普通历史码的首次删除行选取图上的比较行。 -/
def First (x : BTBMS.Std) (i : ℕ) := past i (code x) ∧ ∀ j, tick j i → ¬past j (code x)

theorem first_iff (x : BTBMS.Std) (i : ℕ) : First x i ↔ time i = ρ x := by
  have earlier : (∃ j, tick j i ∧ past j (code x)) ↔ ρ x < time i :=
    R5TriDepth.prior_row R5AdmissibleDomain.prior _ (fun j _ => R5TriDepth.forest j (value_code x))
  have here : past i (code x) ↔ ρ x ≤ time i := R5TriDepth.forest i (value_code x)
  rw [First,here]
  constructor
  · rintro ⟨p,h⟩
    exact le_antisymm (le_of_not_gt fun l => by obtain ⟨j,t,q⟩ := earlier.mpr l;exact h j t q) p
  exact fun h => ⟨h.ge,fun j p q => h.not_gt (earlier.mp ⟨j,p,q⟩)⟩

theorem first_unique (x : BTBMS.Std) : ∃! i, First x i := by
  have l : ρ x < total := Ordinal.typein_lt_type BTBMS.Std.lt _
  obtain ⟨i,_,t⟩ := R5TriDepth.earlier_time (l.trans_eq R5TriDepth.cut_time.symm)
  exact ⟨i,(first_iff x i).mpr t,fun j h => Ordinal.typein_injective tick (((first_iff x j).mp h).trans t.symm)⟩

def row (x : BTBMS.Std) := (first_unique x).choose

theorem row_time (x : BTBMS.Std) : time (row x) = ρ x := (first_iff x _).mp (first_unique x).choose_spec.1

theorem high (x : BTBMS.Std) : ¬gone (row x) D := by
  refine (R5TriDepth.live sound030).mpr ((row_time x).trans_lt ?_)
  exact (Ordinal.typein_lt_type BTBMS.Std.lt x).trans (R5NewClock.ordinary_strict.trans_le
    (Star.down (.here D) ((Path.here D).next 2 (sound030.always _))))

def word (x : BTBMS.Std) := (R5TriDepth.finite sound030 (high x)).choose

theorem selected (x : BTBMS.Std) : trace (row x) D (word x) :=
  (R5TriDepth.finite sound030 (high x)).choose_spec.1

def image (x : BTBMS.Std) := op (run op D (word x)) 0

theorem path (x : BTBMS.Std) : Path D (image x) := by
  have p := below_run (Path.here D) (word x)
  exact p.next 0 ((sound030.ofPath p).always _)

theorem rank (x : BTBMS.Std) : R (image x) = ρ x :=
  (R5TriDepth.finish sound030 (high x) (selected x)).2.trans (row_time x)

theorem upper (x : BTBMS.Std) : R (run op D (word x)) = Order.succ (ρ x) ∧
    Star.certificate (run op D (word x)) D (word x) = true :=
  ⟨(R5TriDepth.finish sound030 (high x) (selected x)).1.trans (congrArg Order.succ (row_time x)),
    R5TriDepth.strict_test (.here D) (high x) (selected x)⟩

theorem digits (x : BTBMS.Std) : fromLimit 0 ([3,0] ++ word x ++ [0]) = image x := by
  have e : fromLimit 0 [3,0] = D := by cbv
  rw [image,←e];simp [fromLimit,run,List.foldl_append]

theorem compare (x y : BTBMS.Std) : keys (image x) < keys (image y) ↔ x.val < y.val := by
  rw [←rank_lt_iff (path x) (path y),rank,rank]
  exact (Ordinal.typein_lt_typein BTBMS.Std.lt)

theorem range {X : Diagram} (p : Path D X) : R X < total ↔ ∃! x, image x = X := by
  constructor
  · intro h
    obtain ⟨x,e⟩ := Ordinal.typein_surj BTBMS.Std.lt h
    refine ⟨x,TR.same_rank (path x) p ((rank x).trans e),?_⟩
    intro y hy
    exact Ordinal.typein_injective BTBMS.Std.lt ((rank y).symm.trans ((congrArg R hy).trans e.symm))
  rintro ⟨x,rfl,_⟩
  rw [rank];exact Ordinal.typein_lt_type BTBMS.Std.lt _

theorem decode (x : BTBMS.Std) (n : ℕ) : keys (image x) < keys (image (point n)) ↔ Uniform.index (enc x.val) ≤ n := by
  rw [←rank_lt_iff (path x) (path _),rank,rank]
  exact Uniform.decode globalWO x n

theorem ceiling (x : BTBMS.Std) :
    let i := Uniform.index (enc x.val)
    ρ x < R (image (point i)) ∧ R (image (point i)) < total ∧
    ∀ n, ρ x < R (image (point n)) ↔ i ≤ n := by
  intro i
  simp only [rank,Graph.ρ,Uniform.decode]
  exact ⟨le_rfl,Ordinal.typein_lt_type BTBMS.Std.lt _,fun _ => Iff.rfl⟩

theorem strict_cut {X : Diagram} (p : Path D X) : R X < total ↔
    ∃ n, ∀ x : BTBMS.Std, keys (image x) ≤ keys X → Uniform.index (enc x.val) ≤ n := by
  constructor
  · intro h
    obtain ⟨z,rfl,_⟩ := (range p).mp h
    exact ⟨_,fun x l => (decode x _).mp (l.trans_lt ((decode z _).mpr le_rfl))⟩
  rintro ⟨n,h⟩
  have u : keys X < keys (image (point n)) := by
    apply lt_of_not_ge
    intro e
    exact lt_irrefl _ ((decode _ _).mpr (h _ e))
  have t := (rank_lt_iff p (path _)).mpr u
  rw [rank] at t;exact t.trans (Ordinal.typein_lt_type BTBMS.Std.lt _)

#print axioms rank
#print axioms range
#print axioms ceiling
#print axioms strict_cut
end R5Pos.Translate
