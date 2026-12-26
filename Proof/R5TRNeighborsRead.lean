import R5TRNeighborsChain
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5TRNeighbors.Native
open BTBMS BTBMS.Scan R5TRTrack R5TRNest R5TRReadback R5TRSplit R5WCode Encodable
open R4Validity (enc)
variable {E : Forest} {D : ℕ → Addr} {L : ℕ}

theorem readTape (v : InL E) (z : R5TRNest.answer (enc E) (D 0) = none) (chain : ∀ i, i < L → Good E D i)
    {j n : ℕ} (H : Forest) {d : EntryAddr} (inside : (site D L j).heightPath <+: d.heightPath)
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
  · exact ⟨p,Nat.add_right_cancel h,support v z chain (j:=j) (c:=atCol d i) inside col g⟩
  · let d' : EntryAddr := ⟨atCol d i,a⟩
    have he : E.heightAt d' = some K := by rw [Tree.heightAt,Tree.entryAt,col,Option.bind_some,g]; rfl
    exact readTape v z chain K (d:=d') (inside.trans (List.prefix_append ..)) he w
  omega
termination_by sizeOf H
decreasing_by
  have one := List.sizeOf_lt_of_mem Cin
  have two := List.sizeOf_lt_of_mem mem
  cases H
  simp [Tree.cols] at one two ⊢
  omega
end R5TRNeighbors.Native
