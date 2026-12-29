import OrdinalBridge.LinkFair
import YNext.TreeReady

set_option autoImplicit false
namespace WeakRelay.LinkFair.Projection
open OmegaY YNext.TreeBook
variable {A B L M N : List ℕ} {K n m d j l x y c r : ℕ} {F G H : Frame} {s t a : Row}

/-- A word of jump degrees cut into m bands at the occurrences of K. -/
inductive Profile (K : ℕ) : List ℕ → ℕ → Prop where
  | nil : Profile K [] 0
  | low {j m : ℕ} {L : List ℕ} : j<K → Profile K L (m+1) → Profile K (j::L) (m+1)
  | high {m : ℕ} {L : List ℕ} : Profile K L m → Profile K (K::L) (m+1)

theorem Profile.initial (K m : ℕ) : Profile K (List.replicate m K) m := by
  induction m with
  | zero => exact .nil
  | succ m ih => rw [List.replicate_succ];exact .high ih

theorem Profile.ins (e : Profile K (A++d::B) m) (h : j<K) :
    Profile K (A++j::d::B) m := by
  induction A generalizing m with
  | nil =>
    cases e with
    | low l t => exact .low h (.low l t)
    | high t => exact .low h (.high t)
  | cons q A ih =>
    cases e with
    | low l t => exact .low l (ih t)
    | high t => exact .high (ih t)

theorem Profile.append (e : Profile K L m) (g : Profile K M n) : Profile K (L++M) (m+n) := by
  induction e with
  | nil => rw [Nat.zero_add];exact g
  | low l _ ih => rw [Nat.succ_add] at ih ⊢;exact .low l ih
  | high _ ih => rw [Nat.succ_add];exact .high ih

/-- Build the word in increasing address order, always paying at the next
K jump. This works even for receivers whose original jump was too low. -/
theorem Profile.build (e : Profile K L m) (A : List ℕ) :
    ∃ n, Edits (A++List.replicate m K) (A++L) n := by
  induction e generalizing A with
  | nil => exact ⟨0,.nil⟩
  | @low j m L h _ ih =>
    obtain ⟨n,f⟩ := ih (A++[j])
    simp only [List.append_assoc,List.singleton_append] at f
    rw [List.replicate_succ] at f ⊢
    refine ⟨1+n,.join ?_ f⟩
    cases K with
    | zero => omega
    | succ k => exact .one (Nat.le_of_lt_succ h)
  | @high m L _ ih =>
    obtain ⟨n,f⟩ := ih (A++[K])
    rw [List.replicate_succ]
    exact ⟨n,by simpa using f⟩

/-- Each entry follows an actual adjacency in the upstream frame, all the way
through the final jump to the common limit. -/
inductive Walk (F : Frame) (x : ℕ) : Row → List ℕ → Prop where
  | done : Walk F x F.limit []
  | more {a : Row} {d : ℕ} {L : List ℕ} : Adj F x a d → Walk F x (a.bump d) L → Walk F x a (d::L)

noncomputable def read : Row → List ℕ → List Row
  | _, [] => []
  | s, d::L => s::read (s.bump d) L

theorem Walk.contains (e : Walk F x s L) (o : F.Ordered) (h : x<F.width) :
    a∈read s L ↔ s≤a ∧ In F x a := by
  induction e with
  | done =>
    simp only [read,List.not_mem_nil,false_iff]
    exact fun g => (o.bounded h g.2).not_ge g.1
  | @more t d L u _ ih =>
    rw [read,List.mem_cons,ih]
    constructor
    · rintro (rfl|⟨l,f⟩)
      · exact ⟨le_rfl,u.leaf⟩
      exact ⟨(Row.lt_bump t d).le.trans l,f⟩
    rintro ⟨l,f⟩
    exact l.eq_or_lt.imp Eq.symm (fun q => ⟨u.stop f q,f⟩)

theorem Walk.start (K r n i x : ℕ) (l : i+n=r+2) :
    Walk («begin» K r m) x (base K i) (List.replicate n K) := by
  induction n generalizing i with
  | zero => rw [Nat.add_zero] at l;subst i;exact .done
  | succ n ih =>
    rw [List.replicate_succ]
    refine .more ⟨⟨base_at K (by omega),?_⟩,?_⟩ (ih (i+1) (by omega))
    · intro b v h
      obtain ⟨j,_,f⟩ := Finset.mem_image.mp (show b∈labels K r from v)
      have t : i<j := (base_increasing K).lt_iff_lt.mp (h.trans_eq f.symm)
      exact ((base_increasing K).monotone (Nat.succ_le_of_lt t)).trans_eq f
    rcases (show i+1≤r+2 by omega).eq_or_lt with f|f
    · exact .inr (congrArg (base K) f)
    exact .inl (base_at K f)

theorem Walk.static (g : Walk F x s L) (p : Push F K c a j) (b : ¬Branch F c a x) :
    Walk (extend F c a j) x s L := by
  induction g with
  | done => exact .done
  | more v _ ih =>
    have f := p.adjacent v
    rw [Push.keep b] at f
    exact .more f ih

theorem Walk.moveRight (g : Walk F x s L) (p : Push F K c a j) (l : a≤s) :
    Walk (extend F c a j) x (move F c a j x s) L := by
  induction g with
  | done => rw [Push.unchanged p.cap];exact .done
  | @more t d L v _ ih =>
    apply Walk.more (p.adjacent v)
    rw [←Push.new_bump l]
    exact ih (l.trans (Row.lt_bump t d).le)

theorem Walk.insert (g : Walk F x s L) (p : Push F K c a j) (b : Branch F c a x) (l : s≤a) :
    ∃ A d B, L=A++d::B ∧ Adj F x a d ∧ Walk (extend F c a j) x s (A++j::d::B) := by
  have q := p.valid b
  induction g with
  | done => exact ((p.base.bounded q.1 q.2).not_ge l).elim
  | @more t d L v g ih =>
    rcases l.eq_or_lt with rfl|l
    · refine ⟨[],d,L,rfl,v,.more (p.fresh b) ?_⟩
      have e := (Walk.more v g).moveRight p le_rfl
      rw [Push.act b,skip_at] at e
      exact e
    obtain ⟨A,i,B,f,h,u⟩ := ih (v.stop q.2 l)
    have w := p.adjacent v
    rw [Push.before l] at w
    exact ⟨d::A,i,B,by rw [f];rfl,h,.more w u⟩

/-- All receiving columns have the right order of jumps, even when the
new level is not smaller than the degree at the previous address. -/
theorem evolve (e : YNext.TreeBook.Edits K n F G) (g : Walk F x 1 L) (w : Profile K L m) :
    ∃ M, Walk G x 1 M ∧ Profile K M m := by
  induction e generalizing L with
  | refl => exact ⟨L,g,w⟩
  | @step H c a j _ p =>
    by_cases h : Branch H c a x
    · obtain ⟨A,d,B,rfl,_,v⟩ := g.insert p h (p.base.positive p.source p.room.leaf)
      exact ⟨_,v,w.ins p.height⟩
    exact ⟨_,g.static p h,w⟩
  | thenDo _ _ e f =>
    obtain ⟨M,u,v⟩ := e g w
    exact f u v

/-- The leftmost permitted master can be implemented in the given order.
A push with a later master has no effect at this column. -/
theorem master (e : YNext.TreeBook.Edits K x F G) (g : Walk F x 1 L) :
    ∃ M n, Walk G x 1 M ∧ Edits L M n := by
  induction e generalizing L with
  | refl => exact ⟨_,0,g,.nil⟩
  | @step H c a j lo p =>
    rcases lo.eq_or_lt with rfl|h
    · obtain ⟨A,d,B,rfl,u,v⟩ := g.insert p (.inl rfl) (p.base.positive p.source p.room.leaf)
      have k := u.maximal p.room p.cap
      cases d with
      | zero => omega
      | succ d => exact ⟨_,1,v,.one (Nat.le_of_lt_succ k)⟩
    exact ⟨_,0,g.static p (p.out h),.nil⟩
  | thenDo _ _ e f =>
    obtain ⟨M,n,u,v⟩ := e g
    obtain ⟨N,m,r,t⟩ := f u
    exact ⟨N,n+m,r,.join v t⟩

def text (z : ℕ → List ℕ) (n : ℕ) := (List.range n).flatMap z

theorem profile_text {z : ℕ → List ℕ} (h : ∀ x, Profile K (z x) m) (n : ℕ) :
    Profile K (text z n) (n*m) := by
  induction n with
  | zero => rw [Nat.zero_mul];exact .nil
  | succ n ih =>
    rw [text,List.range_succ,List.flatMap_append,List.flatMap_singleton,Nat.succ_mul]
    exact ih.append (h n)

/-- Each column occupies a consecutive subword of the same iBLP parent path. -/
theorem section_at {X : IBLP.Diagram} {b a h : ℕ} (g : Strip X b a (A++L++B) h) :
    ∃ p q, Strip X b a A p ∧ Strip X b p L q ∧ Strip X b q B h := by
  have split {p : ℕ} {M N : List ℕ} (w : Strip X b p (M++N) h) :
      ∃ q, Strip X b p M q ∧ Strip X b q N h := by
    induction M generalizing p with
    | nil => exact ⟨p,.nil,w⟩
    | cons j M ih =>
      cases w with
      | cons z f =>
        obtain ⟨q,l,r⟩ := ih f
        exact ⟨q,.cons z l,r⟩
  rw [List.append_assoc] at g
  obtain ⟨p,u,v⟩ := split g
  obtain ⟨q,w,r⟩ := split v
  exact ⟨p,q,u,w,r⟩

theorem column {z : ℕ → List ℕ} {X : IBLP.Diagram} {b a h : ℕ}
    (g : Strip X b a (text z n) h) (l : x<n) :
    ∃ p q, Strip X b p (z x) q := by
  obtain ⟨A,B,e⟩ := List.mem_iff_append.mp (List.mem_range.mpr l)
  rw [text,e,List.flatMap_append,List.flatMap_cons,←List.append_assoc] at g
  obtain ⟨p,q,_,w,_⟩ := section_at g
  exact ⟨p,q,w⟩

/-- Finite dense frames can be read from a concatenation of physical words.
The arrows here are recovered by address membership and column order. -/
structure Record (G : Frame) (K r : ℕ) (z : ℕ → List ℕ) : Prop where
  bands : ∀ x, Profile K (z x) (r+2)
  walks : ∀ x, Walk G x 1 (z x)
  leaves : ∀ x, x<G.width → ∀ s, In G x s ↔ s∈read 1 (z x)
  arrows : ∀ x y s, G.arrow s x y ↔ x<y ∧ y<G.width ∧ s∈read 1 (z x)

theorem record_of (o : G.Ordered) (dense : Dense G)
    (v : ∀ x, ∃ M, Walk G x 1 M ∧ Profile K M (r+2)) : ∃ z, Record G K r z := by
  choose z w p using v
  have leaf (x : ℕ) (l : x<G.width) (s : Row) : In G x s ↔ s∈read 1 (z x) := by
    rw [(w x).contains o l]
    exact ⟨fun u => ⟨o.positive l u,u⟩,And.right⟩
  refine ⟨z,p,w,leaf,?_⟩
  intro x y s
  constructor
  · intro h
    obtain ⟨a,b,c,_⟩ := o.shape h
    exact ⟨a,b,(leaf x (a.trans b) _).mp c⟩
  rintro ⟨a,b,c⟩
  exact dense a b ((leaf x (a.trans b) _).mpr c)


theorem record (e : YNext.TreeBook.Edits K n («begin» K r m) G) :
    ∃ z, Record G K r z := by
  have v (x : ℕ) : ∃ M, Walk G x 1 M ∧ Profile K M (r+2) :=
    evolve e (Walk.start K r (r+2) 0 x (Nat.zero_add _)) (Profile.initial _ _)
  exact record_of e.carry.target.toOrdered (e.dense (original _ _ _)) v

theorem Record.advance {z : ℕ → List ℕ} (f : Record F K r z) (e : YNext.TreeBook.Edits K n F G) :
    ∃ w, Record G K r w := by
  have dense : Dense F := fun x y a l b t =>
    (f.arrows x y a).mpr ⟨l,b,(f.leaves _ (l.trans b) _).mp t⟩
  exact record_of e.carry.target.toOrdered (e.dense dense)
    (fun x => evolve e (f.walks x) (f.bands x))

theorem Walk.unique (g : Walk F x a L) (o : F.Ordered) (u : x<F.width) (f : Walk F x a M) : L=M := by
  induction g generalizing M with
  | done =>
    cases f with
    | done => rfl
    | more w _ => exact ((o.bounded u w.leaf).false).elim
  | more e _ ih =>
    cases f with
    | done => exact ((o.bounded u e.leaf).false).elim
    | more w v =>
      obtain rfl := e.unique w o u
      rw [ih v]

theorem prepend (e : Edits L M n) (A : List ℕ) : Edits (A++L) (A++M) n := by
  induction e with
  | nil => exact .nil
  | one h => simp only [←List.append_assoc];exact .one h
  | join _ _ a b => exact .join a b


/-- Consecutive zero jumps can be traversed before payment. The resulting
word is identical, and the next positive jump always exists within the band. -/
theorem Profile.zero (g : Profile K (A++d::B) m) (k : 0<K) :
    Edits (A++d::B) (A++0::d::B) 1 := by
  have sub : ∃ t, Profile K (d::B) t := by
    induction A generalizing m with
    | nil => exact ⟨m,g⟩
    | cons a A ih =>
      cases g with
      | low _ u => exact ih u
      | high u => exact ih u
  obtain ⟨t,f⟩ := sub
  apply prepend (A:=A)
  clear g
  induction B generalizing d t with
  | nil =>
    cases f with
    | low _ u => cases u
    | high _ =>
      cases K with
      | zero => omega
      | succ K => exact .one (L:=[]) (Nat.zero_le K)
  | cons b B ih =>
    cases d with
    | succ d => exact .one (L:=[]) (Nat.zero_le d)
    | zero =>
      cases f with
      | low _ u => exact prepend (ih _ u) [0]
      | high _ => omega

/-- A sufficient hypothesis for an in-place step in the serial
representation. Every affected column can pay the requested jump locally. -/
def Shared (F : Frame) (c : ℕ) (a : Row) (j : ℕ) :=
  ∀ x, Branch F c a x → Tail F x a (j+1)

variable {z w : ℕ → List ℕ}

theorem local_step (f : Record F K r z) (p : Push F K c a j)
    (g : Record (extend F c a j) K r w) (b : j=0 ∨ Shared F c a j) (l : x<F.width) :
    ∃ n, Edits (z x) (w x) n ∧ (Branch F c a x → n=1) ∧ (¬Branch F c a x → n=0) := by
  by_cases h : Branch F c a x
  · have v := f.walks x
    obtain ⟨A,d,B,e,adj,t⟩ := v.insert p h (p.base.positive p.source p.room.leaf)
    have eq := t.unique p.sound.toOrdered l (g.walks x)
    rw [←eq,e]
    refine ⟨1,?_,fun _ => rfl,fun q => (q h).elim⟩
    rcases b with rfl|b
    · have byBand := f.bands x
      rw [e] at byBand
      exact byBand.zero p.height
    have lt : j<d := adj.maximal (b x h) p.cap
    cases d with
    | zero => omega
    | succ d => exact .one (Nat.le_of_lt_succ lt)
  have v := (f.walks x).static p h
  rw [←v.unique p.sound.toOrdered l (g.walks x)]
  exact ⟨0,.nil,fun q => (h q).elim,fun _ => rfl⟩


open scoped Classical in
noncomputable def cost (F : Frame) (c : ℕ) (a : Row) (m : ℕ) :=
  ∑ x ∈ Finset.range m, if Branch F c a x then 1 else 0

theorem simultaneous (f : Record F K r z) (p : Push F K c a j)
    (g : Record (extend F c a j) K r w) (b : j=0 ∨ Shared F c a j) (l : m≤F.width) :
    Edits (text z m) (text w m) (cost F c a m) := by
  classical
  induction m with
  | zero => simp [text,cost];exact .nil
  | succ m ih =>
    obtain ⟨n,e,t,u⟩ := local_step f p g b (x:=m) l
    have h : cost F c a (m+1) = cost F c a m + n := by
      rw [cost,Finset.sum_range_succ,cost]
      by_cases y : Branch F c a m
      · rw [if_pos y,t y]
      rw [if_neg y,u y]
    rw [text,text,List.range_succ,List.flatMap_append,List.flatMap_append,
      List.flatMap_singleton,List.flatMap_singleton,h]
    exact .join ((ih (Nat.le_of_succ_le l)).suffix (z m)) (prepend e (text w m))

/-- The physical cost is exactly one strict descent for each column in the
upstream branch. The remaining work rows are preserved for the next move. -/
theorem pay {X : IBLP.Diagram} (f : Record F K r z) (p : Push F K c a j)
    (g : Record (extend F c a j) K r w) (b : j=0 ∨ Shared F c a j)
    (s : IBLP.Path IBLP.D X) (v : Board X (text z F.width) (cost F c a F.width+n)) :
    ∃ Y, Runs X Y (cost F c a F.width) ∧ Board Y (text w F.width) n :=
  (simultaneous f p g b le_rfl).play s v

theorem initial_shared (p : 0<K) (h : 0<m) : Shared («begin» K r m) 0 1 0 := by
  intro x _
  have v := (start_here p r h).room
  exact ⟨v.leaf,fun _ a t => v.stop a t⟩

open IBLP.Shift (R)

/-- One physical source works for every finite upstream script and every
request for additional work rows. No bound on the script is chosen in advance. -/
theorem all_columns (d r m : ℕ) :
    ∃ X, IBLP.Path (IBLP.Shift.F (d+1)) X ∧ R X<R (IBLP.Shift.F (d+1)) ∧
      ∀ {G : Frame} {n : ℕ}, YNext.TreeBook.Edits (d+1) n («begin» (d+1) r m) G →
        ∃ z, Record G (d+1) r z ∧ ∀ i, ∃ Y k, Runs X Y (1+k) ∧ R Y<R X ∧
          Board Y (text z G.width) (i+1) ∧ Source Y (text z G.width) := by
  obtain ⟨X,p,q,s⟩ := initial d (m*(r+2)+1)
  refine ⟨X,p,q,?_⟩
  intro G n e
  obtain ⟨z,w⟩ := record e
  have b := profile_text w.bands G.width
  rw [show G.width=m from e.width] at b
  obtain ⟨k,f⟩ := b.build []
  refine ⟨z,w,?_⟩
  intro i
  rw [List.replicate_succ'] at s
  obtain ⟨Y,u,v,g⟩ := s.play (f.suffix [d+1]) i
  refine ⟨Y,k,u,v,?_⟩
  rw [show G.width=m from e.width]
  exact g.reserve (s.valid.trans u.path)

/-- The prepared 23-column startup table of the actual upstream construction. -/
theorem prepared (d r : ℕ) :
    ∃ X Y G z, IBLP.Path (IBLP.Shift.F (d+1)) X ∧ IBLP.Path X Y ∧
      R Y<R X ∧ R X<R (IBLP.Shift.F (d+1)) ∧ Prepared G (d+1) r ∧
      Record G (d+1) r z ∧ Board Y (text z 23) 1 ∧ Source Y (text z 23) := by
  obtain ⟨X,p,q,f⟩ := all_columns d r 23
  obtain ⟨G,⟨e⟩,g⟩ := startup (Nat.succ_pos d) r
  obtain ⟨z,w,h⟩ := f e
  obtain ⟨Y,_,u,v,b⟩ := h 0
  rw [g.width] at b
  exact ⟨X,Y,G,z,p,u.path,v,q,g,w,b⟩


/-- In particular the first upstream push moves all m columns, in order,
within one original diagram. No payment hypothesis is needed for that step. -/
theorem first_payment (d r m : ℕ) (l : 0<m) :
    let F := «begin» (d+1) r m
    ∃ X, IBLP.Path (IBLP.Shift.F (d+1)) X ∧ R X<R (IBLP.Shift.F (d+1)) ∧
      ∀ n, ∃ Y Z z w, IBLP.Path X Y ∧ R Y<R X ∧
        Record F (d+1) r z ∧ Board Y (text z m) (m+n) ∧ Runs Y Z m ∧
        Record (extend F 0 1 0) (d+1) r w ∧ Board Z (text w m) n := by
  classical
  let F := «begin» (d+1) r m
  obtain ⟨X,p,q,f⟩ := all_columns d r m
  refine ⟨X,p,q,?_⟩
  intro n
  have v := start_here (Nat.succ_pos d) r l
  obtain ⟨z,h,g⟩ := f (YNext.TreeBook.Edits.refl (n:=0) (begin_sound _ _ _))
  obtain ⟨w,b⟩ := record (YNext.TreeBook.Edits.step le_rfl v)
  obtain ⟨Y,k,t,u,o,s⟩ := g (m+n-1)
  have a : cost F 0 1 m=m := by
    have all (x : ℕ) (i : x∈Finset.range m) : Branch F 0 1 x :=
      (Nat.zero_le x).eq_or_lt.imp_right (fun j => original _ _ _ j (Finset.mem_range.mp i) v.room.leaf)
    rw [cost,Finset.sum_congr rfl (fun i h => if_pos (all i h))]
    simp
  rw [show m+n-1+1=m+n by omega] at o
  have work : Board Y (text z F.width) (cost F 0 1 F.width+n) := by
    rw [show F.width=m from rfl,a];exact o
  obtain ⟨Z,e,y⟩ := pay h v b (.inl rfl) s.valid work
  change Runs Y Z (cost F 0 1 m) at e
  rw [a] at e
  exact ⟨Y,Z,z,w,t.path,u,h,o,e,b,y⟩


/-- Shared is a genuine restriction. First push only the second column.
The first column may then push at 1, but the second already has jump zero. -/
theorem shared_fails :
    ∃ G, Nonempty (YNext.TreeBook.Edits 2 0 («begin» 2 0 2) G) ∧
      Push G 2 0 1 1 ∧ ¬Shared G 0 1 1 := by
  let F := «begin» 2 0 2
  have h : Push F 2 0 1 0 := start_here (by decide) 0 (by decide)
  have p : Push F 2 1 1 0 :=
    ⟨h.base,by decide,⟨h.room.leaf,fun _ w t => h.room.stop w t⟩,h.cap⟩
  let G := extend F 1 1 0
  have eq : ∀ a, In G 0 a ↔ In F 0 a := by
    intro a
    unfold In G
    rw [p.static (by decide : 0<1)]
  have q : Push G 2 0 1 1 := by
    refine ⟨p.sound,h.source,⟨(eq _).mpr h.room.leaf,?_⟩,
      (base_increasing 2).monotone (by decide : 1≤2)⟩
    intro t v u
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp (show t∈labels 2 0 from (eq _).mp v)
    have pos : 0<j := (base_increasing 2).lt_iff_lt.mp (u.trans_eq e.symm)
    exact ((base_increasing 2).monotone (Nat.succ_le_of_lt pos)).trans_eq e
  refine ⟨G,⟨.step (Nat.zero_le 1) p⟩,q,?_⟩
  intro shared
  have branch : Branch G 0 1 1 := .inr
    ((p.dense (original 2 0 2)) (by decide : 0<1) p.source q.room.leaf)
  have lt := (p.fresh (x:=1) (.inl rfl)).maximal (shared 1 branch) q.cap
  exact (Nat.not_succ_le_zero _ lt)

/-- Costs add in the same order as the upstream proof of `Edits`. -/
noncomputable def work : {F G : Frame} → YNext.TreeBook.Edits K n F G → ℕ
  | _, _, .refl _ => 0
  | _, _, @YNext.TreeBook.Edits.step _ _ F c a _ _ _ => cost F c a F.width
  | _, _, .thenDo e f => work e + work f

def Supported : {F G : Frame} → YNext.TreeBook.Edits K n F G → Prop
  | _, _, .refl _ => True
  | _, _, @YNext.TreeBook.Edits.step _ _ F c a j _ _ => j=0 ∨ Shared F c a j
  | _, _, .thenDo e f => Supported e ∧ Supported f

/-- Actual diagrams at the boundaries of every upstream push. -/
inductive Trace (r : ℕ) : {F G : Frame} → YNext.TreeBook.Edits K n F G →
    IBLP.Diagram → IBLP.Diagram → Prop where
  | same {F : Frame} {X : IBLP.Diagram} (s : Sound F K) : Trace r (.refl s) X X
  | step {F : Frame} {c j : ℕ} {a : Row} {X Y : IBLP.Diagram} {z w : ℕ → List ℕ} {i : ℕ}
      (l : n≤c) (p : Push F K c a j) : Record F K r z → Record (extend F c a j) K r w →
      Board X (text z F.width) (cost F c a F.width+i) → Board Y (text w F.width) i →
      Runs X Y (cost F c a F.width) → Trace r (.step l p) X Y
  | join {F G H : Frame} {e : YNext.TreeBook.Edits K n F G} {f : YNext.TreeBook.Edits K n G H}
      {X Y Z : IBLP.Diagram} : Trace r e X Y → Trace r f Y Z → Trace r (.thenDo e f) X Z

theorem Trace.runs {X Y : IBLP.Diagram} {e : YNext.TreeBook.Edits K n F G}
    (h : Trace r e X Y) : Runs X Y (work e) := by
  induction h with
  | same => exact .nil
  | step _ _ _ _ _ _ t => exact t
  | join _ _ a b => exact .join a b

theorem replay {X : IBLP.Diagram} (e : YNext.TreeBook.Edits K n F G) (h : Supported e)
    (f : Record F K r z) (s : IBLP.Path IBLP.D X) (v : Board X (text z F.width) (work e+m)) :
    ∃ Y w, Trace r e X Y ∧ Record G K r w ∧ Board Y (text w G.width) m := by
  induction e generalizing X z m with
  | refl p => rw [work,Nat.zero_add] at v;exact ⟨X,z,.same p,f,v⟩
  | step l p =>
    obtain ⟨w,g⟩ := f.advance (.step l p)
    obtain ⟨Y,u,q⟩ := pay f p g h s v
    exact ⟨Y,w,.step l p f g v q u,g,q⟩
  | thenDo e g a b =>
    rw [work,Nat.add_assoc] at v
    obtain ⟨Y,w,t,k,d⟩ := a h.1 f s v
    obtain ⟨Z,w',t',k',d'⟩ := b h.2 k (s.trans t.runs.path) d
    exact ⟨Z,w',.join t t',k',d'⟩

theorem one_key (e : YNext.TreeBook.Edits 1 n F G) : Supported e := by
  induction e with
  | refl => trivial
  | step _ p => exact Or.inl (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ p.height))
  | thenDo _ _ a b => exact ⟨a,b⟩

/-- In key length one all scripts can be paid in order after choosing the finite stock.
The same diagram below F(1) handles every future script from this prepared frame. -/
theorem prepared_one (r : ℕ) :
    ∃ X F z, IBLP.Path (IBLP.Shift.F 1) X ∧ R X<R (IBLP.Shift.F 1) ∧
      Prepared F 1 r ∧ Record F 1 r z ∧ Board X (text z 23) 1 ∧
      ∀ {G : Frame} {n : ℕ} (e : YNext.TreeBook.Edits 1 n F G) (m : ℕ), ∃ Y Z w,
        IBLP.Path X Y ∧ R Y<R X ∧ Trace r e Y Z ∧ Record G 1 r w ∧ Board Z (text w G.width) (m+1) := by
  obtain ⟨W,X,F,z,p,q,u,v,h,f,b,s⟩ := prepared 0 r
  refine ⟨X,F,z,p.trans q,u.trans v,h,f,b,?_⟩
  intro G n e m
  obtain ⟨Y,t,l,g⟩ := s.fund (work e+m)
  rw [←h.width,Nat.add_assoc] at g
  obtain ⟨Z,w,o,a,d⟩ := replay e (one_key e) f (s.valid.trans t) g
  exact ⟨Y,Z,w,t,l,o,a,d⟩

#print axioms Trace.runs
#print axioms Profile.zero
#print axioms replay
#print axioms one_key
#print axioms prepared_one
#print axioms shared_fails
#print axioms first_payment
#print axioms simultaneous
#print axioms pay
#print axioms initial_shared
#print axioms Walk.insert
#print axioms master
#print axioms column
#print axioms record
#print axioms all_columns
#print axioms prepared
end WeakRelay.LinkFair.Projection
