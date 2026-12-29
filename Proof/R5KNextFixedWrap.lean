import R5KNextFixedTrace
set_option autoImplicit false
noncomputable section
namespace R5KNextFixed.Trace
open R5KLowerRestart.Inner R5KVarySeed Ordinal
open R5KFairLevels (O)
open R5KFairSpan (Letters head trace times trace_append splitLast)
open Strip (E)
variable {k b n : ℕ} {x : Letters} {α : O} {f : ℕ → Letters}

def Cover (k : ℕ) (f : ℕ → Letters) (α : O) := ∃ P : Family k, Flex P α ∧ ∃ m,
    ∀ ⦃d i t : ℕ⦄ ⦃U W : Word⦄, m ≤ d → U.length = t+1 → 0 < t → History i (U ++ W) →
      trace W = f d → (P.atSize d).fits t t W

theorem Cover.wrap (h : Cover (k+2) f α) (v : Index (k+1)) {a : ℕ → ℕ}
    (e : ∃ m, ∀ d ≥ m, k+1+(v.val d + 1) = a d) :
    Cover k (fun d => a d :: f d) (E α) := by
  obtain ⟨P,u,m,w⟩ := h
  obtain ⟨s,r⟩ := e
  refine ⟨_,enumerate v u,m+s,?_⟩
  intro d i t U W l len pt g tr
  obtain ⟨A,T,rfl,eq⟩ := R5KFairSpan.first tr
  have tail := (List.cons.inj tr).2
  rw [← List.singleton_append,← List.append_assoc] at g
  obtain ⟨B,p⟩ := Strip.raw (erase g (by simp; omega)) (by omega)
  rw [eq,len,Nat.add_sub_cancel,← r d (by omega)] at p
  exact ⟨A,T,rfl,⟨[],B,by simp [R5KFairOverflow.Low],p⟩,w (by omega) (by simp [len]) (by omega) g tail⟩

theorem Cover.absHead (h : Cover (k+2) f α) (l : k+2 ≤ b) :
    Cover k (fun d => b :: f d) (E α) :=
  h.wrap (const _ (b-(k+2))) ⟨0,fun _ _ => by simp only [const]; omega⟩

theorem Cover.relative (x : Letters) (h : Cover (k+2*x.length) f α) :
    Cover k (fun d => lit d x ++ f d) (E^[x.length] α) := by
  induction x generalizing k with
  | nil => simpa [lit] using h
  | cons a x ih =>
    rw [List.length_cons,show k+2*(x.length+1)=k+2+2*x.length by omega] at h
    rw [List.length_cons,Function.iterate_succ_apply']
    exact (ih h).wrap (varying k a) (high k a)

def pattern (x : Letters) (b n d : ℕ) : Letters :=
  let t := lit d x ++ [b+1]
  t ++ times (b::t) n

theorem covers (h : ∀ k, Flex (plane k x) α) (n k b : ℕ)
    (l : k + 2*((x.length+2)*n) ≤ b) :
    Cover k (pattern x b n) (E^[ (x.length+2)*n ] (Order.succ α)) := by
  induction n generalizing k with
  | zero =>
    rw [Nat.mul_zero,Function.iterate_zero_apply]
    refine ⟨_,addOne (h k),k,?_⟩
    intro d i t U W u len pt g tr
    change trace W = (lit d x ++ [b+1]) ++ [] at tr
    rw [List.append_nil] at tr
    obtain ⟨L,A,rfl,e,v⟩ := splitLast tr
    exact ⟨_,_,rfl,⟨rfl,u,e⟩,A,rfl,by omega⟩
  | succ n ih =>
    rw [Nat.mul_succ] at l
    have p := ih (k+2*x.length+2+2) (by omega)
    have q := ((p.absHead (b:=b) (by omega)).absHead (b:=b+1) (by omega)).relative x
    have e : pattern x b (n+1) = fun d => lit d x ++ (b+1)::b::pattern x b n d := by
      funext d
      simp [pattern,times,List.replicate_succ,List.append_assoc]
    rw [e,Nat.mul_succ,Nat.add_comm ((x.length+2)*n),Function.iterate_add_apply,
      Function.iterate_add_apply]
    exact q

/-- 先降成两个绝对头，末头再越过整段复制。每支的 b 取在全部条带底值之上。 -/
theorem amplify {a : ℕ} (h : Cover k (pattern x b (n+1)) α) :
    Flex (plane k (x ++ [a])) α := by
  obtain ⟨P,u,m,w⟩ := h
  apply Flex.via ⟨m+b+2,?_⟩ u
  rintro d l i U W c t len pt le cl ⟨rfl,p,tr⟩ g
  rw [lit_append] at tr
  obtain ⟨V,A,rfl,e,v⟩ := splitLast (a:=d+a+1) tr
  rw [← List.append_assoc] at g ⊢
  have g' : History i (U ++ V ++ [] ++ [A]) := by simpa using g
  obtain ⟨T,r,s,t⟩ := cut (a:=b+1) (by simp; omega) (by simp [trace]) (by omega) g' 1
  rw [List.append_nil] at r t
  change trace T = [b+1] ++ [b+1] at s
  obtain ⟨L,R,rfl,y,z⟩ := splitLast s
  rw [← List.append_assoc,List.append_assoc U V L] at r
  have hi : ∀ j ∈ trace (V ++ L), b < j := by
    rw [trace_append,y]
    intro j hj
    rcases List.mem_append.mp hj with u|u
    · exact large e _ (by omega) j u
    obtain rfl := List.mem_singleton.mp u; omega
  obtain ⟨B,f,eq,lt⟩ := cut (by omega) hi (by omega) r n
  rw [List.append_assoc] at f
  rw [List.append_assoc,List.append_assoc U (V ++ L) [R],List.append_assoc V L [R],← List.append_assoc U V (L ++ [R])] at lt
  have tr' : trace (V ++ L ++ B) = pattern x b (n+1) d := by
    rw [trace_append,eq,trace_append,e,y]; rfl
  exact ⟨_,w (by omega) len pt f tr',f,(lt.trans t).le⟩

#print axioms amplify
end R5KNextFixed.Trace
