import R5TRNeighborsParent
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
namespace R5TRNeighbors
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.Calibration OneY.PairPTO.ACA.Second
open GapStudy GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open R5AdmissibleDomain Primitive TBMS.Native R5WCode Encodable Denumerable R5UpperSeeds
open R5TRTrack R5TRAlignment R5TRReadback
open Primrec (fst snd const)
noncomputable section
open R5TRSplit
open GapStudy.ThreeSort.Local R5TRClock R5TRAlignment.Frame R5TRRegistration R5TRFibres
open R5TRPropagate (Window)
variable {M : Model} {G : Ground M} {m : ℕ} {path : R5TRClock.Path m G}
  [LinearOrder M.N] [Zero M.N] {R : RawModel M.pred} (f : Frame path R) {D : Frozen G}
  {W : Window G} {F : M.F} {p q x y : M.R} {n : ℕ} {i a H b J j l r k s t d z : M.N}

variable {f}

omit [LinearOrder M.N] [Zero M.N] in
theorem live {A : Axis M} {c : M.R} (e : (sum G (point G) A).lt c (stop G)) : False := by
  rcases e with ⟨_,⟨_,_,v⟩|⟨_,_,v,_⟩⟩|⟨_,⟨_,_,v⟩,_⟩
  · exact apart G _ _ v.symm
  · exact v.1 rfl
  exact apart G _ _ v.symm

theorem beforeEnd (facts : Facts M) (f : Frame path R) (g : D.Whole R q b J y)
    (e : Words.wins G D.alphabet x y d) : d < len R J := by
  by_contra ne
  have l := e.2
  rw [D.padded f facts g (by rw [R.less]; exact ne)] at l
  exact live l

theorem different (h : D.Whole R p a H x) (e : Words.wins G D.alphabet x y d) :
    G.col x d ≠ G.col y d := by
  intro eq
  exact D.alphabetPaid.order.irrefl _ (by rw [h]; exact D.letterMem ..) (eq.symm ▸ e.2)

theorem impossible (h : D.Whole R p a H x) (g : D.Whole R q b J y)
    (e : Words.wins G D.alphabet x y d) (le : t ≤ d) (rev : D.alphabet.lt (G.col y t) (G.col x t)) : False := by
  have a : D.alphabet.has (G.col x t) := by rw [h]; exact D.letterMem ..
  have b : D.alphabet.has (G.col y t) := by rw [g]; exact D.letterMem ..
  rcases le.eq_or_lt with rfl|lt
  · exact D.alphabetPaid.order.irrefl _ a (D.alphabetPaid.order.trans _ _ _ a b a e.2 rev)
  rw [←e.1 _ (by rw [R.less]; exact lt)] at rev
  exact D.alphabetPaid.order.irrefl _ a rev

/-- A shorter right block would be followed by a new root exactly where
an interior first parent must occur on the left. -/
theorem noRight (facts : Facts M) (src : f.At s a j k H)
    (h : D.Whole R p a H x) (g : D.Whole R q b J y)
    (e : Words.wins G D.alphabet x y d) (l : i < count R a H) (r : i < count R b J)
    (same : leftEnd R a H i = leftEnd R b J i) (fin : finishAt R b J i ≤ d)
    (v : rightEnd R b J i < rightEnd R a H i) : False := by
  let t := rightEnd R b J i
  have lt : i < R.S i := by rw [R.s]; exact R.M.lt_next _
  have ll : leftEnd R a H i < t := by rw [same]; exact ((laws R facts _ _ _ _).1 r).2.2 lt
  have u := interior facts src (i:=i) (t:=t) ⟨l,not_lt.mpr ll.le,v⟩ ll
  have w : R.S i < count R b J := by
    by_contra ne
    have q := (laws R facts (owner R b) J (R.S i) i).2.1 ne
    change offset R J (startAt R (owner R b) J (R.S i)) ≤ d at fin
    rw [q,(span R facts J i i i).2.1] at fin
    exact (beforeEnd facts f g e).not_ge fin
  obtain ⟨rv,par,_⟩ := (laws R facts _ _ _ i).1 w
  have lv : t < width R H := v.trans_le (bounds facts l).2
  have eq : offset R J t = offset R H t :=
    (synchronize f facts g h (fun j k => (e.1 j k).symm) rv.le fin).2
  have m : offset R J t < d := by
    refine lt_of_le_of_ne fin ?_
    intro z
    apply different h e
    rw [←z,readOpen f facts g rv,eq,readOpen f facts h lv]
  have rev := directed f facts h g lv rv u par
  rw [←eq] at rev
  exact impossible h g e (by rw [R.s]; exact (R.M.next _ _).mpr m) rev
end
end R5TRNeighbors
