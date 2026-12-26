import R5TRRestoreBarrier
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5TRRestore.Native
open BTBMS BTBMS.Scan R5TRTrack R5TRNest R5TRReadback R5TRSplit R5WCode Encodable
open R4Validity (enc)
open R5TRNeighbors.Native (atCol Traced)
variable {E : Forest} {D : ℕ → Addr} {L : ℕ}

theorem readTape (v : InL E) (z : R5TRNest.answer (enc E) (D 0) = none) (chain : ∀ i, i < L → Good E D i)
    {n : ℕ} (H : Forest) {d : EntryAddr} (ok : d.col = address (D L) ∨ Barrier E (address (D L)) d.col)
    (hs : E.heightAt d = some H) (m : n+2 ∈ (tapes (encode (enc H))).1) :
    ∃ p, n = p+1 ∧ Traced D L p := by
  rw [flatten,R4Validity.columns,flat,List.mem_flatMap] at m
  obtain ⟨c,h,w⟩ := m
  obtain ⟨C,Cin,rfl⟩ := List.mem_map.mp h
  obtain ⟨i,ci⟩ := List.mem_iff_getElem?.mp Cin
  have col : E.colAt (atCol d i) = some C := by rw [Tree.colAt,Tree.forestAt_heightPath,hs]; exact ci
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,spooled,R4Validity.entries,spool,
    List.mem_flatMap] at w
  obtain ⟨t,tin,w⟩ := (w.resolve_right (by omega)).resolve_left (by omega)
  obtain ⟨⟨p,K⟩,mem,rfl⟩ := List.mem_map.mp tin
  obtain ⟨a,g⟩ := List.mem_iff_getElem?.mp mem
  rcases w with (h|w)|h
  · exact ⟨p,Nat.add_right_cancel h,support v z chain (c:=atCol d i) (inside v ok (List.prefix_refl _)) col g⟩
  · let d' : EntryAddr := ⟨atCol d i,a⟩
    have he : E.heightAt d' = some K := by rw [Tree.heightAt,Tree.entryAt,col,Option.bind_some,g]; rfl
    exact readTape v z chain K (d:=d') (.inr (inside v ok (List.prefix_refl _))) he w
  omega
termination_by sizeOf H
decreasing_by
  have one := List.sizeOf_lt_of_mem Cin
  have two := List.sizeOf_lt_of_mem mem
  cases H
  simp [Tree.cols] at one two ⊢
  omega

theorem readSpool (v : InL E) (z : R5TRNest.answer (enc E) (D 0) = none) (chain : ∀ i, i < L → Good E D i)
    {n j : ℕ} {c : ColAddr} {C : Column} (col : E.colAt c = some C)
    (ok : c = address (D L) ∧ skip (R4Validity.col C) ≤ j ∨ Barrier E (address (D L)) c)
    (m : n+2 ∈ spool ((R4Validity.col C).entries.drop j)) : ∃ p, n = p+1 ∧ Traced D L p := by
  rw [spool,R4Validity.entries,←List.map_drop,List.mem_flatMap] at m
  obtain ⟨u,mem,w⟩ := m
  obtain ⟨⟨p,K⟩,h,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,g⟩ := List.mem_iff_getElem?.mp h
  rw [List.getElem?_drop] at g
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at w
  rcases w with (a|a)|a
  · refine ⟨p,Nat.add_right_cancel a,?_⟩
    rcases ok with ⟨rfl,s⟩|b
    · exact .inr (afterCut v z chain col (s.trans (Nat.le_add_right ..)) g)
    exact support v z chain b col g
  · have e : E.heightAt ⟨c,j+i⟩ = some K := by rw [Tree.heightAt,Tree.entryAt,col,Option.bind_some,g]; rfl
    exact readTape v z chain K (ok.imp_left And.left) e a
  omega

open R5TRLastWord

theorem full (std : IsStd E) (z : R5TRNest.answer (enc E) (D 0) = none) (chain : ∀ i, i < L → Good E D i)
    {a : Addr} {j k i n : ℕ} {H : TBMS.Native.Expr} (src : slot (enc E) (a,j) = some (k,H))
    (lt : i < (starts (number a+1) H).length)
    (eq : D L = (heightPath (a,j),place (number a+1) H i))
    (m : let pos := place (number a+1) H
         let c := source H (pos i)
         n+2 ∈ (tapes (encode (spliceRoot c (skip c) (portion H (pos i+1) (pos (i+1)))))).1) :
    ∃ p, n = p+1 ∧ Traced D L p := by
  rw [slot_enc,Option.map_eq_some_iff] at src
  obtain ⟨⟨p,F⟩,he,h⟩ := src
  change (p+1,enc F) = _ at h
  cases h
  let e : EntryAddr := ⟨address a,j⟩
  have hs : E.heightAt e = some F := by rw [Tree.heightAt,he]; rfl
  let pos := place (number a + 1) (enc F)
  have base : atCol e (pos i) = address (D L) := by rw [eq]; rfl
  obtain ⟨q,g,w,_⟩ := R5TRNeighbors.oldHead std hs (marked lt).1
  have first : (parents E (atCol e (pos i)))[0]? = some (e.col.num 0) :=
    (congrArg some (Nat.succ.inj (w.symm.trans (marked lt).2))) ▸ g
  have innerAt (j) (u : pos i < j) (w : j < pos (i+1)) :
      ∃ q, (parents E (atCol e j))[0]? = some q ∧ e.col.num 0 < q := by
    have lim : j < (enc F).columns.length := by
      by_cases l : i+1 < (starts (number a+1) (enc F)).length
      · exact w.trans (marked l).1
      exact w.trans_eq (out (not_lt.mp l))
    obtain ⟨q,z,g,b⟩ := R5TRNeighbors.oldHead std hs lim
    exact ⟨q,z,lt_of_le_of_ne b fun v => inner u w (g.trans (congrArg Nat.succ v.symm))⟩
  have v := Closure.std_inL std
  dsimp only at m
  rw [tape] at m
  simp only [List.mem_append,List.mem_cons] at m
  rcases m with a|m|a|m
  · omega
  · have lim : pos i < F.cols.length := by
      have d := (marked lt).1
      rw [R4Validity.columns,List.length_map] at d; exact d
    have col : E.colAt (atCol e (pos i)) = some F.cols[pos i] := by
      rw [Tree.colAt,Tree.forestAt_heightPath,hs]; exact List.getElem?_eq_getElem lim
    have tc : source (enc F) (pos i) = R4Validity.col F.cols[pos i] := by
      rw [source,R4Validity.columns,List.getElem?_map,List.getElem?_eq_getElem lim]; rfl
    rw [tc] at m
    exact readSpool v z chain col (.inl ⟨base,le_rfl⟩) m
  · omega
  rw [flatten,portion,TBMSY.Band.list_columns,R4Validity.columns,flat,List.mem_flatMap] at m
  obtain ⟨c,h,m⟩ := m
  obtain ⟨d,g⟩ := List.mem_iff_getElem?.mp h
  rw [List.getElem?_drop] at g
  have lim := (List.getElem?_eq_some_iff.mp g).choose
  rw [List.length_take] at lim
  rw [List.getElem?_take_of_lt (by omega),List.getElem?_map] at g
  obtain ⟨C,u,rfl⟩ := Option.map_eq_some_iff.mp g
  have col : E.colAt (atCol e (pos i + 1 + d)) = some C := by rw [Tree.colAt,Tree.forestAt_heightPath,hs]; exact u
  have barr := bodyBarrier v first innerAt (t:=pos i + 1 + d) (by omega) ((show _ < _ from (lt_min_iff.mp lim).1))
  rw [base] at barr
  simp only [spooled,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at m
  exact readSpool v z chain (j:=0) col (.inr barr) ((m.resolve_right (by omega)).resolve_left (by omega))
end R5TRRestore.Native
