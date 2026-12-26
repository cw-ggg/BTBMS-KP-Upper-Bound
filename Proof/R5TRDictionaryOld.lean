import R5TRDictionaryDepth
import R5TRCursorColour
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace R5TRDictionary
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame R5TRReadback
open R5TRAssembly R5TRHigher R5TRHigher.Join R5TRCursor R5TRBooks
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R} {facts : Facts M}
  {a : Start f facts} {s : Stage G} {u : Program.State a s} {J : Program a}
  {n : ℕ} {p x y : M.R} {b H i j k : M.N}

open OneY.PairPTO OneY.PairPTO.Calibration GapStudy.ThreeSort.Arithmetic R5TRTrack R5WCode
open R5TRSplit (len)

def emptyKey (a : Start f facts) := (a.D.existsWhole R (stop G) R.zero R.zero).choose

theorem emptyAt (a : Start f facts) (i : M.N) : G.col (emptyKey a) i = stop G := by
  have e : len R R.zero = R.zero := by
    exact transfer facts R (((program_pr pr_length).comp Raw.PR.zero).eq Raw.PR.zero) (by
      intro t
      track_std
      rw [tapes_zero]; rfl) i
  apply a.D.padded f facts (a.D.existsWhole ..).choose_spec.1
  rw [R.less,show program pr_length R R.zero = R.zero from e,R.z]
  exact not_lt.mpr (R.M.zero _)

open scoped Classical in
def untag (a : Start f facts) : ℕ → M.R → M.R :=
  Nat.rec (motive:=fun _ => M.R → M.R) (fun _ => emptyKey a) (fun _ prev c =>
    if G.col c G.zero = G.numeral G.zero then prev (G.col c G.one) else G.col c G.one)

def decode (a : Start f facts) (n : ℕ) (c : M.R) := untag a n (G.col c G.one)

theorem oldTag (a : Start f facts) (n : ℕ) (x : M.R) :
    untag a (n+1) (left G x) = untag a n x := by
  simp only [untag]
  rw [left,(R5TRBooks.sides G _ _).1,(R5TRBooks.sides G _ _).2,if_pos rfl]

theorem newTag (a : Start f facts) (n : ℕ) (x : M.R) :
    untag a (n+1) (right G x) = x := by
  simp only [untag]
  rw [right,(R5TRBooks.sides G _ _).1,(R5TRBooks.sides G _ _).2,
    if_neg (fun e => G.ar.succ_ne _ (G.numeral_inj e))]

theorem readDye (h : a.D.Whole R p b H x) (e : (readings path).level H < grade G n) :
    decode a n (right G (dye G n ((readings path).level H) x)) = x := by
  rw [decode,right,(R5TRBooks.sides G _ _).2]
  induction n with
  | zero =>
    have z : H = G.zero := by
      by_contra nz
      have t := (R5TRRank.equations facts G H).2 nz
      change R5TRRank.level.get G.ar.raw H < G.succ G.zero at e
      rw [t,Ground.succ,f.p.succ,R.s] at e
      have l := (R.M.next _ _).mp (R.M.lt_next_iff.mp e)
      rw [Ground.zero,f.p.zero,R.z] at l
      exact (R.M.zero _).not_gt l
    rw [Ground.zero,f.p.zero] at z
    subst H
    change emptyKey a = x
    by_contra neq
    obtain ⟨t,_,d⟩ := Words.first G neq
    refine d ((emptyAt a t).trans ?_)
    have v := (a.D.existsWhole R (stop G) R.zero R.zero).choose_spec.1
    exact (R5TRLastWord.close f h
      ((R5TRNeighbors.closedAt f v).mp (emptyAt a t))).symm
  | succ n ih =>
    have z : M.pred lessIndex ((readings path).level H) (grade G (n+1)) := by rw [R.less]; exact e
    rw [dyeSucc]
    rcases Words.beforeNext G (n:=grade G n) z with l|l
    · rw [R.less] at l; rw [if_neg l.ne,oldTag,ih l]
    rw [if_pos l,newTag]

def Issued (a : Start f facts) (g : M.N) (y : M.R) := ∃ i b j k H p,
  f.At i b j k H ∧ R5TRRank.level.get R.toRaw H = g ∧ a.D.Whole R p b H y

theorem rowKey (h : (a.rows n s).colors.has x) : Issued a (grade G n) x := by
  obtain ⟨p,j,t⟩ := h
  obtain ⟨_,i,b,d,k,H,rfl,v,e,w⟩ := (a.D.read f n _ _ _ _).mp t
  change R5TRRank.level.get G.ar.raw H = _ at e
  rw [R5TRRank.level.agree G.ar.raw R.toRaw] at e
  exact ⟨_,_,_,_,_,_,v,e,w⟩

theorem nextGrade (_f : Frame path R) (n : ℕ) : grade G n < grade G (n+1) := by
  have l := G.ar.lt_succ (grade G n)
  rw [R.less] at l; exact l

theorem oldKey (tr : J.Trace n s u) (h : s.colors.has x) :
    untag a n x = emptyKey a ∨ ∃ g, g < grade G n ∧ Issued a g (untag a n x) := by
  induction tr generalizing x with
  | origin => exact .inl rfl
  | @push n s u tr K pay t ih =>
    rcases h with ⟨y,v,rfl⟩|⟨y,v,rfl⟩
    · erw [oldTag a n y]
      exact (ih v).imp_right fun ⟨g,e,w⟩ => ⟨_,e.trans (nextGrade f n),w⟩
    erw [newTag a n y]
    exact .inr ⟨_,nextGrade f n,rowKey v⟩

theorem separate (tr : J.Trace n s u) (h : s.colors.has x) (v : (a.rows n s).colors.has y) :
    a.D.Lt (untag a n x) y := by
  obtain ⟨i,b,j,k,H,p,d,e,w⟩ := rowKey v
  rcases oldKey tr h with z|⟨_,l,_,_,_,_,_,_,c,g,r⟩
  · have pos : R.zero < rankAt R H := by
      rw [rankAtEq facts,e,R.z]
      change 0 < G.succ _
      rw [Ground.succ,f.p.succ,R.s]; exact (R.M.zero _).trans_lt (R.M.lt_next _)
    have op := (pairRead facts d w pos).1
    rw [z]
    refine ⟨double R R.zero,?_,?_⟩
    · intro t l
      rw [R.less,double,(sumLaw facts R _ R.zero).1,R.z] at l
      exact ((R.M.zero _).not_gt l).elim
    rw [emptyAt,op]; exact .inl ⟨⟨_,rfl,rfl⟩,.inl ⟨_,.inl ⟨_,rfl,rfl⟩,rfl⟩⟩
  exact tower facts c d r w (g.trans_lt (l.trans_eq e.symm))

theorem strictOld (tr : J.Trace n s u) (h : s.colors.has x) (v : s.colors.has y) (l : s.colors.lt x y) :
    a.D.Lt (untag a n x) (untag a n y) := by
  induction tr generalizing x y with
  | origin => exact (l.1 rfl).elim
  | @push n s u tr K pay t ih =>
    rcases h with ⟨x,h,rfl⟩|⟨x,h,rfl⟩ <;> rcases v with ⟨y,v,rfl⟩|⟨y,v,rfl⟩
    · erw [oldTag a n x,oldTag a n y]; exact ih h v (unlow l)
    · erw [oldTag a n x,newTag a n y]; exact separate tr h v
    · exact (back l).elim
    erw [newTag a n x,newTag a n y]
    exact (a.D.compare f n _ _ _).mp (unhigh l)

theorem order (tr : J.Trace n s u) (h : (sum G (point G) s.colors).has x)
    (v : (sum G (point G) s.colors).has y) (l : (sum G (point G) s.colors).lt x y) (nz : x ≠ stop G) :
    a.D.Lt (decode a n x) (decode a n y) := by
  rcases h with ⟨_,e,rfl⟩|⟨x,h,rfl⟩
  · exact (nz (congrArg _ e)).elim
  rcases v with ⟨_,_,rfl⟩|⟨y,v,rfl⟩
  · exact (back l).elim
  rw [decode,decode,(R5TRBooks.sides G _ _).2,(R5TRBooks.sides G _ _).2]
  exact strictOld tr h v (unhigh l)
end
end R5TRDictionary
