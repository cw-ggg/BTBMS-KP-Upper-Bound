import R5KLowerPriceScan

/-! Replay each source cut, including the dummy-root case. -/
set_option autoImplicit false
namespace R5KLowerPrice.Bridge
open BTBMS R5KLowerRestart
open R5KLowerRestart.Inner (Row Word blocks)
variable {i u c n j a b v : Nat} {D X : Word} {P Q R : Row}

theorem glyph_start (v a : Nat) : R4Lower.Starts (R4Validity.enc (glyph v a)) (v+1) := by
  rw [encode]
  suffices e : ∃ es, (R4Validity.col (digits v a)).entries = (v+1,.nil) :: es by
    obtain ⟨es,h⟩ := e
    exact ⟨_,[],_,es,rfl,h⟩
  cases a with
  | zero => exact (repeated v 0).1
  | succ a =>
    rw [digits]; split
    · simp [R4Validity.entries,R4Validity.cell,R4Validity.enc_empty]
    exact (repeated v (a-v+1)).1

theorem first {T : Column} (p a : Nat) :
    R4Lower.First (R4Validity.col ((p,glyph (p+1) a)::T)) (p+1) := by
  exact ⟨_,_,by rw [R4Validity.entries]; rfl,glyph_start _ _⟩

namespace Site
variable (s : Site i u)

theorem first_line {p : Nat} :
    R4Lower.First (R4Validity.col (s.line (p+1) ((p,a)::R))) (u+1+(p+1)) := by
  simp only [line,List.map_cons,symbol,← Nat.add_assoc]
  exact first _ _

theorem rows (h : RowsAt 0 (D ++ [P ++ (c,a)::R])) (hc : c < D.length) :
    forkRows u (s.word D) (s.line D.length P) c := by
  have hl := s.word_length (D:=D) (by omega)
  unfold forkRows inner QB.History.Phys.rawFrame host
  rw [hl]
  refine ⟨by simp [R4Validity.columns,Tree.cols,hl],?_,?_⟩
  · intro k lo _ hi
    simp only [R4Validity.columns,Tree.cols,List.getElem?_map]
    let m := k-(u+1)
    have lm : m < D.length := by unfold m; omega
    have ek : k=u+1+m := by unfold m; omega
    by_cases z : m=0
    · have eq : (s.word D)[k-(u+1)]? = some (dummy u) := by
        change (s.word D)[m]? = _
        rw [z]; rfl
      rw [eq,Option.map_some]
      exact ⟨_,rfl,by rw [ek,z]; exact first _ _⟩
    have idx := List.getElem?_eq_getElem lm
    obtain ⟨_,⟨e,_⟩|⟨p,a,T,e,g⟩⟩ := h.left m _ idx
    · omega
    have eq := s.word_get (Nat.pos_of_ne_zero z) idx
    rw [g,show m=p+1 by omega] at eq
    rw [show k-(u+1)=p+1 by omega,eq,Option.map_some]
    exact ⟨_,rfl,by rw [show k=u+1+(p+1) by omega]; exact s.first_line⟩
  · dsimp only
    obtain ⟨_,⟨e,_⟩|⟨p,a,T,e,g⟩⟩ := h.last
    · omega
    cases P with
    | nil =>
      have eq := (Prod.mk.inj (List.cons.inj g).1).1
      exact .inl ⟨rfl,by omega⟩
    | cons x P =>
      rw [List.cons_append,List.cons.injEq] at g
      rw [g.1,e]
      exact .inr s.first_line

theorem cut (h : RowsAt 0 (D ++ [P ++ (c,a)::R])) (hc : c < D.length) (lt : b < a)
    (n : Nat) : Move u (s.word (D ++ [P ++ (c,a)::R]))
      (s.word (D ++ blocks D c (P ++ [(c,b)]) (n+1))) := by
  have hp : P.length ≤ D.length := by
    have l := rowLength h.last.1 h.last.low
    simp at l; omega
  have op := Op.cut (R:=s.line D.length R) n (by rw [s.word_length (by omega)]; exact hc)
    (by simp [s.word_length (D:=D) (by omega),line,hp]) (s.rows h hc)
    (s.inc (v:=u+1+D.length) (by omega) lt)
  rw [s.word_add (by omega),s.word_add (by omega),← s.batch_ok h.left hc (by simp)]
  have step := Move.act op
  simpa only [lines,List.zipIdx_cons,List.zipIdx_nil,List.map_nil,List.map_cons,line,List.map_append,
    pivot,host,s.word_length (D:=D) (by omega),symbol] using step

theorem beginPrice (s : Site i u) (k : Nat) (hk : 0 < k) :
    s.word [[],[(0,i+k)]] = single u (u+2+k) := by
  simp [word,lines,line,single,dummy,symbol,num,hk.ne']

theorem beginMove : Move u (top u) (single u (u+2+5)) := by
  let s : Site 0 u := ⟨id,strictMono_id,by simp⟩
  have g : RowsAt 0 [[],[(0,6)]] := by
    rintro (_|_|k) R h <;> simp at h
    · subst R; exact ⟨by simp [Desc],.inl ⟨rfl,rfl⟩⟩
    subst R; exact ⟨by simp [Desc],.inr ⟨_,_,_,rfl,rfl⟩⟩
  rw [top,← s.beginPrice _ (by decide),← s.beginPrice _ (by decide)]
  exact s.cut (D:=[[]]) (P:=[]) (c:=0) (a:=6) (b:=5) (R:=[]) g (by decide) (by decide) 0

theorem fromTau (g : Inner.History i D) : Run u (single u (u+2+5)) (s.word D) := by
  induction g with
  | start =>
    rw [s.beginPrice _ (by decide)]
    exact .nil
  | @drop D R _ l ih =>
    rw [s.word_add (by omega)] at ih
    exact QB.History.Path.trans ih (.cons (by simpa [lines] using
      (Move.act (.erase (s.line D.length R)) : Move u (s.word D ++ [s.line D.length R])
        (s.word D ++ []))) .nil)
  | @cut D P c a R b n old hc lt _ pos ih =>
    obtain _|n := n
    · omega
    exact QB.History.Path.trans ih (.cons (s.cut (shape old) hc lt n) .nil)

theorem compile (g : Inner.History i D) : History u (s.word D) :=
  .cons beginMove (s.fromTau g)

end Site
end R5KLowerPrice.Bridge
