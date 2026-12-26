import R5TRBooksTable
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRBooks
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback
noncomputable section
open R5TRPropagate R5WCode R5TRFibres
open OmegaY.PTO.Gap.SetTree (Term)
variable {M : Model} {G : Ground M} (W : Window G) (F : M.F)
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} (f : Frame path R) (facts : Facts M) {X : Type} {Γ : Ctx M X}

abbrev Loc (M : Model) := M.R × M.N

def key (G : Ground M) (a : Loc M) := Table.key (G:=G) a.1 a.2

def bare (a : Loc M) := ∃ k, R5TRPropagate.entry R (col f a.1) a.2 = R.S (R.pair k R.zero)

def head (a : Loc M) (b : M.R) := Tag f a.1 a.2 b ∧ (names W).has b

def Same (a b : Loc M) := (∃ d, head W f a d ∧ head W f b d) ∧ bare f a ∧ bare f b

variable (L : M.F)

def Diff (a b : Loc M) := ∃ d e, head W f a d ∧ head W f b e ∧
    ((names W).lt d e ∨ d = e ∧ ((bare f a ∧ ¬bare f b) ∨
      (¬bare f a ∧ ¬bare f b ∧ G.edge L (key G a) (key G b))))

def shiftAt (R : RawModel M.pred) (a : Loc M) (n : M.N) : Loc M := (a.1,R5TRTrack.add R a.2 n)

def Lex (a b : Loc M) := ∃ n,
  (∀ j, j < n → Same W f (shiftAt R a j) (shiftAt R b j)) ∧
  Diff W f L (shiftAt R a n) (shiftAt R b n)

/-- The remaining comparison is only used on two terminal cursors of the
same name. At exhaustion this compares the bodies, at a positive head it
includes the positive slot and the rest of the block. -/
structure Terminal : Prop where
  irr : ∀ a d, head W f a d → ¬bare f a → ¬G.edge L (key G a) (key G a)
  trans : ∀ a b c d, head W f a d → head W f b d → head W f c d →
    ¬bare f a → ¬bare f b → ¬bare f c → G.edge L (key G a) (key G b) →
    G.edge L (key G b) (key G c) → G.edge L (key G a) (key G c)

variable {W f L} {a b c : Loc M} {d e : M.R}
include facts

theorem unique (h : head W f a d) (v : head W f a e) : d = e := by
  have nz (k : M.N) : R.S k ≠ R.zero := by
    rw [R.s,R.z]; exact ne_of_gt ((R.M.zero k).trans_lt (R.M.lt_next k))
  rcases h.1 with ⟨z,rfl⟩|⟨p,J,u,r⟩ <;> rcases v.1 with ⟨t,rfl⟩|⟨q,H,g,s⟩
  · rfl
  · exact (nz _ (g.symm.trans z)).elim
  · exact (nz _ (u.symm.trans t)).elim
  have k := congrArg R.left (R.succ_injective (u.symm.trans g))
  rw [R.left_pair,R.left_pair] at k
  subst q
  exact refUnique f facts r s

theorem sameTrans (h : Same W f a b) (v : Same W f b c) : Same W f a c := by
  obtain ⟨⟨d,x,y⟩,u,_⟩ := h
  obtain ⟨⟨e,z,t⟩,_,r⟩ := v
  obtain rfl := unique facts y z
  exact ⟨⟨_,x,t⟩,u,r⟩

theorem diffSame (h : Diff W f L a b) (v : Same W f b c) : Diff W f L a c := by
  obtain ⟨d,e,x,y,r⟩ := h
  obtain ⟨⟨z,u,t⟩,k,_⟩ := v
  obtain rfl := unique facts y u
  refine ⟨d,e,x,t,.inl (r.resolve_right ?_)⟩
  rintro ⟨_,⟨_,l⟩|⟨_,l,_⟩⟩ <;> exact l k

theorem sameDiff (h : Same W f a b) (v : Diff W f L b c) : Diff W f L a c := by
  obtain ⟨⟨d,x,y⟩,u,k⟩ := h
  obtain ⟨e,z,w,t,r⟩ := v
  obtain rfl := unique facts y w
  refine ⟨d,z,x,t,r.imp_right fun p => ⟨p.1,.inl ⟨u,?_⟩⟩⟩
  exact (p.2.resolve_right (fun l => l.1 k)).2

theorem diffTrans (t : Terminal W f L) (h : Diff W f L a b) (v : Diff W f L b c) :
    Diff W f L a c := by
  obtain ⟨d,e,x,y,r⟩ := h
  obtain ⟨k,z,u,w,s⟩ := v
  obtain rfl := unique facts y u
  refine ⟨d,z,x,w,?_⟩
  rcases r with l|⟨rfl,r⟩ <;> rcases s with m|⟨rfl,s⟩
  · exact .inl ((namesPaid W).order.trans _ _ _ x.2 y.2 w.2 l m)
  · exact .inl l
  · exact .inl m
  refine .inr ⟨rfl,?_⟩
  rcases r with ⟨p,q⟩|⟨p,q,l⟩ <;> obtain ⟨_,n,m⟩ := s.resolve_left (fun j => q j.1)
  · exact .inl ⟨p,n⟩
  exact .inr ⟨p,n,t.trans _ _ _ _ x y w p q n l m⟩

theorem lexTrans (t : Terminal W f L) (h : Lex W f L a b) (v : Lex W f L b c) : Lex W f L a c := by
  obtain ⟨n,u,r⟩ := h
  obtain ⟨j,z,s⟩ := v
  rcases lt_trichotomy n j with l|rfl|l
  · exact ⟨n,fun _ k => sameTrans facts (u _ k) (z _ (k.trans l)),diffSame facts r (z _ l)⟩
  · exact ⟨n,fun _ k => sameTrans facts (u _ k) (z _ k),diffTrans facts t r s⟩
  exact ⟨j,fun _ k => sameTrans facts (u _ (k.trans l)) (z _ k),sameDiff facts (u _ l) s⟩

theorem lexIrr (t : Terminal W f L) (h : Lex W f L a a) : False := by
  obtain ⟨_,_,d,e,x,y,r⟩ := h
  obtain rfl := unique facts x y
  rcases r with l|⟨_,⟨p,q⟩|⟨p,_,q⟩⟩
  · exact (namesPaid W).order.irrefl _ x.2 l
  · exact q p
  exact t.irr _ _ x p q

open OneY.PairPTO OneY.PairPTO.Calibration Encodable Denumerable
open GapStudy.ThreeSort.Arithmetic OmegaY.PTO.Sentence

theorem sumLaw (R : RawModel M.pred) (i j : M.N) :
    R5TRTrack.add R i R.zero = i ∧
    R5TRTrack.add R i (R.S j) = R5TRTrack.add R (R.S i) j := by
  have v := transfer facts R (P:=fun B z => R5TRTrack.add B (B.left z) B.zero = B.left z ∧
      R5TRTrack.add B (B.left z) (B.S (B.right z)) = R5TRTrack.add B (B.S (B.left z)) (B.right z))
    (by unfold R5TRTrack.add; track_pr) (by
      intro z
      unfold R5TRTrack.add
      action_std
      simp [Nat.succ_add,Nat.add_assoc]) (R.pair i j)
  simp only [R.left_pair,R.right_pair] at v
  exact v

theorem shZero (R : RawModel M.pred) (x : Loc M) : shiftAt R x R.zero = x := by
  rw [shiftAt,(sumLaw facts R _ R.zero).1]

theorem shSucc (R : RawModel M.pred) (x : Loc M) (j : M.N) :
    shiftAt R x (R.S j) = shiftAt R (x.1,R.S x.2) j := by
  simp only [shiftAt,(sumLaw facts R _ j).2]

theorem lexStep : Lex W f L a b ↔ Diff W f L a b ∨ Same W f a b ∧
    Lex W f L (a.1,R.S a.2) (b.1,R.S b.2) := by
  have sz (n : M.N) : R.zero < R.S n := by
    rw [R.z,R.s]; exact R.M.lt_next_iff.mpr (R.M.zero _)
  have ss (j n : M.N) : R.S j < R.S n ↔ j < n := by
    rw [R.s,R.M.lt_next_iff,R.M.next]
  constructor
  · rintro ⟨n,u,v⟩
    rcases R5TRTrack.view R n with rfl|⟨j,rfl⟩
    · rw [shZero facts,shZero facts] at v; exact .inl v
    have z := u _ (sz j)
    rw [shZero facts,shZero facts] at z
    rw [shSucc facts,shSucc facts] at v
    refine .inr ⟨z,j,fun k h => ?_,v⟩
    rw [←shSucc facts,←shSucc facts]; exact u _ ((ss _ _).mpr h)
  rintro (v|⟨z,j,u,v⟩)
  · refine ⟨R.zero,fun k h => ?_,by rwa [shZero facts,shZero facts]⟩
    rw [R.z] at h; exact (not_lt.mpr (R.M.zero _) h).elim
  refine ⟨R.S j,?_,by rwa [shSucc facts,shSucc facts]⟩
  intro k h
  rcases R5TRTrack.view R k with rfl|⟨n,rfl⟩
  · rwa [shZero facts,shZero facts]
  rw [shSucc facts,shSucc facts]; exact u _ ((ss _ _).mp h)

omit facts in
theorem bareIff {k J : M.N} (x : R5TRPropagate.entry R (col f a.1) a.2 = R.S (R.pair k J)) :
    bare f a ↔ J = R.zero := by
  refine ⟨?_,fun e => ⟨_,e ▸ x⟩⟩
  rintro ⟨p,z⟩
  have h := congrArg R.right (R.succ_injective (x.symm.trans z))
  rwa [R.right_pair,R.right_pair] at h

theorem erase (x : head W f a d) (y : head W f b d) (p : bare f a) :
    Lex W f L a b ↔ ¬bare f b ∨ bare f b ∧ Lex W f L (a.1,R.S a.2) (b.1,R.S b.2) := by
  rw [lexStep facts]
  constructor
  · rintro (⟨_,_,u,v,r⟩|⟨⟨_,_,q⟩,h⟩)
    · obtain rfl := unique facts x u
      obtain rfl := unique facts y v
      rcases r with l|⟨_,⟨_,q⟩|⟨k,_⟩⟩
      · exact ((namesPaid W).order.irrefl _ x.2 l).elim
      · exact .inl q
      exact (k p).elim
    exact .inr ⟨q,h⟩
  rintro (q|⟨q,h⟩)
  · exact .inl ⟨_,_,x,y,.inr ⟨rfl,.inl ⟨p,q⟩⟩⟩
  exact .inr ⟨⟨⟨_,x,y⟩,p,q⟩,h⟩

end
end R5TRBooks
