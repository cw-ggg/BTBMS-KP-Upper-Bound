import R5TRHigherCuts
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
namespace R5TRHigher
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres
noncomputable section
variable {M : Model} {G : Ground M}

variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} {B : Table G} {C : Run G} {n : ℕ}
  {D : Frozen G} {A : Axis M} {s t x y b : M.R}
namespace Run
/-- The dictionary reads actual keys. Its domain consists of paid colours only.
The full frozen comparison below is not assumed well founded. -/
structure Lex (f : Frame path R) (B : Table G) (C : Run G) (D : Frozen G) : Prop where
  read : ∀ x i a d j p H, M.upper x B.domain → x = name G i a (limit R (B.columns x)) d →
    f.At i a j p H → D.Whole R (mother G i a d) a H (C.key x j)
  rebase : ∀ x i a d j p H J, M.upper x B.domain → x = name G i a (limit R (B.columns x)) d →
    f.At i a j p H → f.At i a (R.S j) p J → Before R J H →
    D.Lt (C.key x (R.S j)) (C.key x j)
  heads : ∀ x y i j p q H J, M.upper x B.domain → M.upper y B.domain →
    B.head R x i p H → B.head R y j q J → B.nameAt x p B.α → B.nameAt y q B.α →
    (B.lt x i y j ↔ D.Lt (C.key x i) (C.key y j) ∨
      C.key x i = C.key y j ∧ B.lt x (R.S i) y (R.S j))

/-- The consumed and the skipped cases are tested against the same word.
The other kind of stop is at a grade outside this event's paid segment. -/
def AppendAt (C : Run G) (A : Axis M) (x : M.R) (j : M.N) (q : M.R) :=
  ∃ u, Words.has G A (stop G) u ∧ Words.has G A (stop G) q ∧
    Push G A (stop G) u (C.colour x j) q
structure Ink (R : RawModel M.pred) (B : Table G) (C : Run G) (D : Frozen G) (A : Axis M)
    (decode : M.R → M.R) (height : M.R → M.N) : Prop where
  paid : Paid A
  least : ∀ x, A.has x → ¬ A.lt x (stop G)
  order : ∀ x y, A.has x → A.has y → A.lt x y → x ≠ stop G → D.Lt (decode x) (decode y)
  ceiling : ∀ s t x p H, C.axis.has s → C.Prev t s → C.X B s x →
    B.head R x (C.cut t x) p H → C.cut t x < C.cut s x →
    R5TRRank.level.get R.toRaw H < height s
  towers : ∀ x y i j p q H J, M.upper x B.domain → M.upper y B.domain →
    B.head R x i p H → B.head R y j q J →
    R5TRRank.level.get R.toRaw H < R5TRRank.level.get R.toRaw J → D.Lt (C.key x i) (C.key y j)
  letter : ∀ s t x p H, C.axis.has s → C.Prev t s → C.right (C.boundary s) = s → C.X B s x →
    let i := C.cut t x
    B.head R x i p H → R5TRRank.level.get R.toRaw H < height s →
    let v := C.word x i
    decode (C.colour x i) = C.key x i ∧
    ∃ u, Words.has G A (stop G) u ∧ Words.has G A (stop G) v ∧
      Push G A (stop G) u (C.colour x i) v ∧
      (Words.axis G A (stop G)).lt u (C.boundary s) ∧
      ((v = C.boundary s ∧ i < C.cut s x) ∨ (Words.axis G A (stop G)).lt (C.boundary s) v)

variable {decode : M.R → M.R} {height : M.R → M.N}

theorem pushes (h : C.Clock B R n) (a : Ink R B C D A decode height)
    (hs : C.axis.has s) (p : C.Prev t s) (dx : C.X B s x) (dt : C.X B t x)
    {k H : M.N} (e : B.head R x (C.cut t x) k H) (l : C.cut t x < C.cut s x) :
    C.right (C.boundary s) = s ∧ decode (C.colour x (C.cut t x)) = C.key x (C.cut t x) ∧
    C.AppendAt A x (C.cut t x) (C.boundary s) := by
  obtain ⟨r,q⟩ := hit h hs p dx dt le_rfl l
  rw [q] at r
  obtain ⟨u,v,b,c,d,_⟩ := a.letter s t x _ _ hs p r dx e (a.ceiling s t x _ _ hs p dx e l)
  exact ⟨r,u,by rw [←q]; exact ⟨v,b,c,d⟩⟩

theorem mixed (h : C.Clock B R n) (a : Ink R B C D A decode height)
    (hs : C.axis.has s) (p : C.Prev t s) (dx : C.X B s x) (dt : C.X B t x) (dy : C.X B s y)
    {k H q J : M.N} (e : B.head R x (C.cut t x) k H) (v : B.head R y (C.cut t y) q J)
    (l : C.cut t x < C.cut s x) (m' : C.cut s y = C.cut t y) :
    D.Lt (C.key x (C.cut t x)) (C.key y (C.cut t y)) := by
  by_cases small : R5TRRank.level.get R.toRaw J < height s
  · obtain ⟨r,d,u,b,c,z⟩ := pushes h a hs p dx dt e l
    obtain ⟨d',w,i,j,k',o,se⟩ := a.letter _ _ _ _ _ hs p r dy v small
    have high := se.resolve_left fun g => (ne_of_lt g.2) m'.symm
    have lt := overshoot a.paid a.least i j c z k' o high
    obtain ⟨l',⟨_,m⟩,eq,_⟩ := z
    obtain ⟨v',_,eq',_⟩ := k'
    rw [←d,←d']
    refine a.order _ _ (eq ▸ c.1 l') (eq' ▸ j.1 v') lt ?_
    exact fun t => a.least _ (b.1 l') (by rwa [eq,t] at m)
  exact a.towers _ _ _ _ _ _ _ _ dx.1.1 dy.1.1 e v
    ((a.ceiling _ _ _ _ _ hs p dx e l).trans_le (le_of_not_gt small))

theorem keyMem (lex : Lex f B C D) (h : Table.Letters f B) (facts : Facts M)
    (dx : M.upper x B.domain) {i k H : M.N} (e : B.head R x i k H) (j : M.N) :
    D.alphabet.has (G.col (C.key x i) j) := by
  obtain ⟨s,b,d,eq,col⟩ := h.source _ dx
  rw [lex.read _ _ _ _ _ _ _ dx eq ((R5TRTrack.slot_of_column R facts col i).trans e) j]
  exact D.letterMem _ _ _ _ _

omit [LinearOrder M.N] [Zero M.N] in
theorem keyTrans {u v w : M.R} (a : ∀ i, D.alphabet.has (G.col u i))
    (b : ∀ i, D.alphabet.has (G.col v i)) (c : ∀ i, D.alphabet.has (G.col w i))
    (p : D.Lt u v) (q : D.Lt v w) : D.Lt u w := by
  obtain ⟨i,s,l⟩ := p
  obtain ⟨j,t,r⟩ := q
  rcases Words.triN G i j with e|rfl|e
  · exact ⟨i,fun k h => (s k h).trans (t k (G.ar.linear.trans _ _ _ h e)),by rwa [←t i e]⟩
  · exact ⟨i,fun k h => (s k h).trans (t k h),D.alphabetPaid.order.trans _ _ _ (a i) (b i) (c i) l r⟩
  exact ⟨j,fun k h => (s k (G.ar.linear.trans _ _ _ h e)).trans (t k h),by rwa [s j e]⟩

theorem moved (lex : Lex f B C D) (h : Table.Letters f B) (facts : Facts M)
    (dx : M.upper x B.domain) {i k H : M.N} (e : B.head R x i k H) (tag : B.nameAt x k B.α)
    (v : B.tag R x (R.S i) b) : B.names.lt b B.α ∨ (b = B.α ∧
      ∃ J, B.head R x (R.S i) k J ∧ (C.key x (R.S i) = C.key x i ∨ D.Lt (C.key x (R.S i)) (C.key x i))) := by
  rcases v with ⟨_,rfl⟩|⟨q,J,a,r⟩
  · exact .inl (h.least _ h.named (Ne.symm h.genuine))
  obtain ⟨s,b,d,eq,col⟩ := h.source _ dx
  have u : f.At s b i k H := (R5TRTrack.slot_of_column R facts col i).trans e
  have w : f.At s b (R.S i) q J := (R5TRTrack.slot_of_column R facts col _).trans a
  rcases nextParent f facts u w with l|⟨rfl,r'⟩
  · exact .inl (h.earlier _ _ _ _ _ dx l tag r)
  refine .inr ⟨h.same _ _ _ _ r tag,_,a,?_⟩
  rcases (laws R facts H J J).2.2.resolve_left r' with rfl|lt
  · exact .inl ((D.existsWhole _ _ _ _).unique (lex.read _ _ _ _ _ _ _ dx eq w)
      (lex.read _ _ _ _ _ _ _ dx eq u))
  exact .inr (lex.rebase _ _ _ _ _ _ _ _ dx eq u w lt)

theorem nonincrease (h : C.Clock B R n) (lex : Lex f B C D) (book : Table.Letters f B)
    (facts : Facts M) (hs : C.axis.has s) (p : C.Prev t s) (dx : C.X B s x) (dt : C.X B t x)
    (a : B.tag R x (C.cut t x) B.α) (v : B.tag R x (C.cut s x) b) :
    b = B.α ∨ B.names.lt b B.α := by
  rcases advance h hs p dx dt with eq|⟨eq,_⟩
  · rw [eq] at v; exact .inl (Table.unique book v a)
  obtain ⟨k,H,e,z⟩ := Table.read book a
  rw [eq] at v
  exact (moved lex book facts dx.1.1 e z v).symm.imp_left And.left

theorem compareStep (h : C.Clock B R n) (lex : Lex f B C D) (book : Table.Letters f B)
    (a : Ink R B C D A decode height) (facts : Facts M) (hs : C.axis.has s) (p : C.Prev t s)
    (dx : C.X B s x) (dt : C.X B t x) (dy : C.X B s y) (du : C.X B t y)
    (i : B.tag R x (C.cut t x) B.α) (j : B.tag R y (C.cut t y) B.α)
    (v : B.tag R y (C.cut s y) b) (l : B.lt y (C.cut t y) x (C.cut t x)) :
    B.lt y (C.cut s y) x (C.cut s x) := by
  obtain ⟨k,H,e,g⟩ := Table.read book i
  obtain ⟨q,J,r,u⟩ := Table.read book j
  have next {x : M.R} (eq : C.cut s x = R.S (C.cut t x)) : C.cut t x < C.cut s x := by
    rw [eq,R.s]; exact R.M.lt_next _
  rcases advance h hs p dx dt with ex|⟨ex,_⟩ <;> rcases advance h hs p dy du with ey|⟨ey,_⟩
  · rwa [ex,ey]
  · have lt := mixed h a hs p dy du dx r e (next ey) ex
    rw [ey] at v
    rw [ey,ex]
    rcases moved lex book facts dy.1.1 r u v with earlier'|⟨_,K,z,w⟩
    · exact book.priority _ _ _ _ _ _ dy.1.1 dx.1.1 v i earlier'
    apply (lex.heads _ _ _ _ _ _ _ _ dy.1.1 dx.1.1 z e u g).mpr
    left
    rcases w with eq|d
    · rwa [eq]
    exact keyTrans (keyMem lex book facts dy.1.1 z) (keyMem lex book facts dy.1.1 r)
      (keyMem lex book facts dx.1.1 e) d lt
  · exact (book.asymm _ _ _ _ dy.1.1 dx.1.1 l ((lex.heads _ _ _ _ _ _ _ _ dx.1.1 dy.1.1 e r g u).mpr
      (.inl (mixed h a hs p dx dt dy e r (next ex) ey)))).elim
  obtain ⟨_,cx,_,hx,_,vx⟩ := pushes h a hs p dx dt e (next ex)
  obtain ⟨_,cy,_,hy,_,vy⟩ := pushes h a hs p dy du r (next ey)
  have eq := cy.symm.trans ((congrArg decode (lastKey a.least hy hx vy vx)).trans cx)
  rw [ex,ey]
  exact ((lex.heads _ _ _ _ _ _ _ _ dy.1.1 dx.1.1 r e u g).mp l).resolve_left (by
    rintro ⟨j,_,lt⟩
    rw [eq] at lt
    exact D.alphabetPaid.order.irrefl _ (keyMem lex book facts dx.1.1 e j) lt) |>.2
end Run
end
end R5TRHigher
