import R5TRNestFollow
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 3000
namespace R5TRNest
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRTrack R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRBooks
noncomputable section
open R5TRPropagate R5WCode R5TRFibres
variable {M : Model} {G : Ground M} {W : Window G} {F : M.F}
variable {m : ℕ} {path : R5TRClock.Path m G} [LinearOrder M.N] [Zero M.N]
  {R : RawModel M.pred} {f : Frame path R} (facts : Facts M)
variable {s L D i j n : M.N} {A x b : M.R}
variable {k : M.N} {H C : M.F} {P : Axis M}
local notation "t" => event G (R.S k) false
variable {q tok : M.R}
local notation "α" => stamp G (G.pair q tok)
local notation "u" => event G k true

def EarlierAlias (f : Frame path R) (x y : M.R) := ∃ s n D A i E B,
    G.col x G.zero = mother G s (R.M.atIndex D n) (data G n D A) ∧
    Log f s n D A ∧ i < n ∧ Prefix R G i D E A B ∧
    G.col y G.zero = mother G s (R.M.atIndex D i) (data G i E B)

def ReachedPrefix (f : Frame path R) (s D k i : M.N) (A y : M.R) :=
  ∃ a E B, a ≤ i ∧ Prefix R G a D E A B ∧
    G.col y G.zero = mother G s (R.M.atIndex D a) (data G a E B) ∧
    Arrives R (f.p.stateAt s) (R.S (R.S k)) (R.M.atIndex D i) (R.M.atIndex D a)

def SenderPath (f : Frame path R) (k : M.N) (q tok x b y : M.R) :=
  ∃ s L D A i, Logged f x s L D A ∧ i < L ∧ G.col A i = stamp G (G.pair q tok) ∧
    R.S k < limit R (col f x) ∧
    f.At s (R.M.atIndex D L) (R.S k) (R.S (idNum R D i)) R.zero ∧
    sees R (R.M.atIndex D L) (R.M.atIndex D i) ∧ PathTo f x s L D A i k b ∧
    ReachedPrefix f s D k i A y

theorem SenderPath.earlier {y : M.R} (p : SenderPath f k q tok x b y) : EarlierAlias f x y := by
  obtain ⟨s,L,D,A,_,l,h,_,_,_,_,_,a,E,B,r,v,w,_⟩ := p
  exact ⟨s,L,D,A,a,E,B,l.2.1,l.1,r.trans_lt h,v,w⟩

include facts in
theorem leastRetained (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P) H) (hx : M.upper x (domain W F f))
    (l : Logged f x s L D A) (hi : i < L) (start : Retained W H f s D k A b j i)
    (goal : b ≠ absent G → G.col A j = b) (hb : (names W).has b)
    (bad : Bad G (Row W F f C H t b)) :
    ∃ y, InUnion W H t y ∧ Tag f y (pos f t y) b ∧ ReachedPrefix f s D k i A y := by
  have low := (arrivesLow f s D k i).and (retainedLow W H f s D k A b j)
  have self := arrivesSelf facts R (f.p.stateAt s) (R.S (R.S k)) (R.M.atIndex D i)
  obtain ⟨a,⟨travel,aim,E,B,y,p,e,sel⟩,mini⟩ := leastNumber G low ⟨i,self,start⟩
  have le : a ≤ i := le_of_not_gt (fun z => mini _ (by rw [R.less]; exact z) ⟨self,start⟩)
  have bound := le.trans_lt hi
  obtain ⟨d,hd,w⟩ := sel
  obtain ⟨ad,v,m,r,eq⟩ := (read h (here G _ _) hd y).mp w
  have g : Tag f y (pos f t y) d := by rw [←eq]; exact (m.1.1 r).2
  by_cases z : d = b
  · exact ⟨y,⟨d,hd,w⟩,by rwa [←z],a,E,B,le,p,e,travel⟩
  have hy : M.upper y (domain W F f) := by rw [←eq]; exact (m.1.1 r).1.1
  obtain ⟨a',lt,sig,travel',aim',lower⟩ := followTag facts c hx l bound hy p e g z aim goal travel
  obtain ⟨⟨q',tok',rfl,_,moms⟩,_⟩ := ad.resolve_right (fun first => first _ hb lower bad)
  have fam : Family W H t q' := by
    intro n
    obtain ⟨v',y',vok,_,w',pick⟩ := moms n
    exact ⟨y',w',v',vok,pick⟩
  exact (mini a' (by rw [R.less]; exact lt) ⟨travel',fromFamily l.1 (lt.trans bound) sig fam aim'⟩).elim

include facts in
theorem senderPath (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P) H) (hx : M.upper x (domain W F f))
    (oldTag : Tag f x (pos f u x) α) (newTag : Tag f x (pos f t x) b)
    (lt : (names W).lt b α) (sel : Family W H t q) (bad : Bad G (Row W F f C H t b)) :
    ∃ y, InUnion W H t y ∧ Tag f y (pos f t y) b ∧ SenderPath f k q tok x b y := by
  obtain ⟨s,L,D,A,l⟩ := logged c hx
  obtain ⟨i,hi,w,ltK,slot,res,path'⟩ := hitPath facts c hx l oldTag newTag lt
  have hb := (memHead W F f c hx newTag).2
  suffices ∃ y, InUnion W H t y ∧ Tag f y (pos f t y) b ∧ ReachedPrefix f s D k i A y by
    obtain ⟨y,v,g,z⟩ := this
    exact ⟨y,v,g,s,L,D,A,i,l,hi,w,ltK,slot,res,path',z⟩
  rcases path' with ⟨z,_⟩|⟨j,_,r,lt',v,_,_,walk'⟩
  · exact leastRetained facts c h hx l hi (fromFamily (j:=R.zero) l.1 hi w sel (.inl z))
      (fun ne => (ne z).elim) hb bad
  exact leastRetained facts c h hx l hi (fromFamily l.1 hi w sel (.inr ⟨lt',r,walk'⟩))
    (fun _ => v) hb bad

include facts in
theorem sender (c : Chart G (axis W) (Update f) F)
    (h : Chart G (cells W) (Rule W F f C P) H) (hx : M.upper x (domain W F f))
    (oldTag : Tag f x (pos f u x) α) (newTag : Tag f x (pos f t x) b)
    (lt : (names W).lt b α) (sel : Family W H t q) (bad : Bad G (Row W F f C H t b)) :
    ∃ y, InUnion W H t y ∧ Tag f y (pos f t y) b ∧ EarlierAlias f x y := by
  obtain ⟨y,v,g,p⟩ := senderPath facts c h hx oldTag newTag lt sel bad
  exact ⟨y,v,g,p.earlier⟩
end
end R5TRNest
