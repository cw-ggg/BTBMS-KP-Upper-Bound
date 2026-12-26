import R5TRPageNaked
import R5TRCursor
import R5TRDictionary
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace R5TRPage
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Local
open R5AdmissibleDomain R5UpperSeeds R5TRClock R5TRAlignment R5TRAlignment.Frame
open R5TRRegistration R5TRReadback R5TRPropagate R5TRFibres R5TRHigher R5TRBooks
open R5TRAssembly
noncomputable section
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} {f : Frame path R}
  {facts : Facts M} {a : Start f facts} {s t b x y : M.R} {i j : M.N}
open R5TRCursor
variable {n : ℕ} {st : Stage G} {u : Program.State a st} {c : Codes G}

/-- The common leading letter need not be a request stamp. Both lookups are
in the original logs, with the residual comparison at the two successor slots. -/
theorem lex (real : a.L = R5TRLastWord.L f a.W facts) (r : Span a) (c : Codes G) (b : M.R) :
    Run.Lex f (focus a b) (r.run c b) a.D := by
  have z := r.lex c b (R5TRDictionary.dictionary real b)
  refine ⟨z.read,z.rebase,?_⟩
  intro x y i j p q H J dx dy e d l k
  change M.upper x (domain a.W a.F f) at dx
  change M.upper y (domain a.W a.F f) at dy
  obtain ⟨v,rv⟩ := R5TRLastWord.readExists a.D dx i
  obtain ⟨w,rw'⟩ := R5TRLastWord.readExists a.D dy j
  obtain ⟨_,rv',sv⟩ := R5TRDictionary.segment dx rv e
  obtain ⟨_,rw'',sw⟩ := R5TRDictionary.segment dy rw' d
  obtain ⟨_,hx'⟩ := R5TRLastWord.nextHead facts a.writes dx i
  obtain ⟨_,hy'⟩ := R5TRLastWord.nextHead facts a.writes dy j
  have hx := memHead a.W a.F f a.writes dx (i:=i) (b:=b) (.inr ⟨p,H,e,(lookupAt f x p b).mp l⟩)
  have hy := memHead a.W a.F f a.writes dy (i:=j) (b:=b) (.inr ⟨q,J,d,(lookupAt f y q b).mp k⟩)
  change G.edge (R5TRBooks.compare a.W f a.L) (Table.key (G:=G) x i) (Table.key (G:=G) y j) ↔
    _ ∨ _ ∧ G.edge (R5TRBooks.compare a.W f a.L) (Table.key (G:=G) x (R.S i)) (Table.key (G:=G) y (R.S j))
  rw [real]
  exact ((R5TRLastWord.agreement facts a.writes dx dy hx hy).trans
    ((R5TRLastWord.onReads facts rv rw').trans ((R5TRLastWord.skipHead facts a.writes dx dy rv rw' hx hy).trans
      (R5TRDictionary.payload f facts sv sw)))).trans (or_congr Iff.rfl (and_congr Iff.rfl
      ((R5TRLastWord.agreement facts a.writes dx dy hx' hy').trans ((R5TRLastWord.onReads facts rv' rw'').trans
        (R5TRLastWord.skipOpen facts rv' rw''))).symm))

local notation "P" => u.r.p

theorem stopped (v : Made a n st u c) (hs : (P).axis.has s) (p : (P).Prev t s)
    (dx : (P).XAt s x) (hx : Tag f x ((P).cursor.atCut t x) (absent G)) :
    (P).cursor.atCut s x = (P).cursor.atCut t x := by
  have d := (u.r.sound.prev t p.1 _ (dx.2 t p.1 p.2.1)).1
  have clk := u.r.clock c (absent G) (v.prefixes _)
  have active := u.r.dom c (absent G)
  exact fixed (u.r.sound.source _ dx.1) hx
    (Run.monotone clk hs p.1 p.2.1 ((active _ _).mpr dx) ((active _ _).mpr d))
    (v.tracks.range _ _ hs dx).2

theorem higherMade (real : a.L = R5TRLastWord.L f a.W facts) (v : Made a n st u c) :
    (P).Adjacent a := by
  intro s t hs p b x y dx dy hx hy cmp
  have src := u.r.sound.source _ dx.1
  rcases (memHead a.W a.F f a.writes src hx).2 with hb|hb
  · change b = absent G at hb
    subst b
    unfold Page.cmp
    rw [stopped v hs p dx hx,stopped v hs p dy hy]
    exact ⟨⟨_,hx,.inl rfl⟩,cmp⟩
  have full := Span.allTags (v.prefixes b)
  obtain ⟨z,_,ix⟩ := full _ hs _ dx
  obtain ⟨w,_,iy⟩ := full _ hs _ dy
  let C := u.r.run c b
  let B := focus a b
  have clk : C.Clock B R n := by
    have k := u.r.clock c b (v.prefixes b)
    refine ⟨k.paid,k.beginAt,k.first,k.endAt,k.lastAt,k.start,k.stop,?_,k.different⟩
    intro r z hr dz j
    refine (k.passed r z hr dz j).trans (or_congr Iff.rfl (and_congr Iff.rfl ?_))
    constructor <;> intro h <;> exact ⟨h.marker,h.named,h.covered,h.test⟩
  have ink : Run.Ink R B C a.D (sum G (point G) st.colors)
      (R5TRDictionary.decode a n) (R5TRDictionary.height G n) := by
    have k := R5TRDictionary.ink v b
    exact ⟨k.paid,k.least,k.order,k.ceiling,k.towers,k.letter⟩
  have atS {x} (d : (P).XAt s x) : C.X B s x := (u.r.dom c b _ _).mpr d
  have atT {x} (d : (P).XAt s x) : C.X B t x :=
    (u.r.dom c b _ _).mpr (u.r.sound.prev t p.1 _ (d.2 _ p.1 p.2.1)).1
  have T := tag a b
  have d := lex real u.r c b
  have l := lettersAt a hb
  exact ⟨⟨z,ix,Run.nonincrease clk d l facts hs p (atS dx) (atT dx) ((T _ _ _).mpr hx)
      ((T _ _ _).mpr ix)⟩,
    Run.compareStep clk d l ink facts hs p (atS dx) (atT dx) (atS dy) (atT dy)
      ((T _ _ _).mpr hx) ((T _ _ _).mpr hy) ((T _ _ _).mpr iy) cmp⟩

theorem higher (real : a.L = R5TRLastWord.L f a.W facts) (tr : (program a).Trace n st u) :
    (P).Adjacent a := by
  obtain ⟨_,v⟩ := made tr
  exact higherMade real v
end
end R5TRPage
