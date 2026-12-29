import OrdinalBridge.Cap.ReachCheck
set_option autoImplicit false
namespace OrdinalBridge.TbmsLower.Higher.Multi.More
open IBLP IBLP.WF030 IBLP.Shift IBLP.Shift.TR Ordinal TBMS.PTO Nested
open Forest (attach After join_eq tail_step)
open scoped Ordinal
noncomputable section

/-- Newest decoration first. The empty list contains only the first row. -/
abbrev Trail := List Diagram
def ValidTail (P : Trail) := ∀ Y ∈ P, Path IBLP.D Y
def span : Trail → ℕ
  | [] => 1
  | Y::P => span P + 3 + Y.length
def mass : Trail → Ordinal.{0}
  | [] => 0
  | Y::P => mass P + ω ^ R Y

def pin (u : ℕ) (P : Trail) := u+span P+1
def cap (a b u t : ℕ) : Line := ⟨3,[a,b,u+1,t,t+1,t+2],[t+1]⟩
def duo (a b u t : ℕ) : Diagram := [⟨2,[a,b,u+1,t],[]⟩,⟨3,[a,b,u+1,t,t+1],[]⟩]
def spike (a b u t : ℕ) := duo a b u t ++ [cap a b u t]
def body (a b u : ℕ) : Trail → Diagram
  | [] => [⟨1,[a,b,u+1],[]⟩]
  | Y::P => body a b u P ++ attach (u+span P) (spike a b u (pin u P)) Y

def bare (a b u : ℕ) (P : Trail) := body a b u P ++ duo a b u (pin u P)

def stream (P : Trail) : ℕ → ℕ → Diagram
  | _,0 => []
  | c,n+1 => bare c (c+1) (c+1) P ++ stream P (pin (c+1) P) n

variable {a b u t n : ℕ} {V Y Z : Diagram} {P : Trail}

theorem span_pos (P : Trail) : 0 < span P := by cases P <;> simp [span]
theorem body_len (a b u : ℕ) (P : Trail) : (body a b u P).length = span P := by
  induction P with
  | nil => rfl
  | cons Y P ih => simp [body,attach,spike,duo,ih,span];omega
theorem bare_len (a b u : ℕ) (P : Trail) : (bare a b u P).length = span P+2 := by
  simp [bare,duo,body_len]

theorem body_empty (a b u : ℕ) (P : Trail) : body a b u ([]::P) = bare a b u P ++ [cap a b u (pin u P)] := by
  simp [body,attach,spike,bare]

theorem relocate {f : ℕ → ℕ} (h : ∀ x, u < x → f x=x+n) :
    (body a b u P).map (pushLine f) = body (f a) (f b) (u+n) P := by
  have w : f (u+1)=u+n+1 := by rw [h _ (by omega)];omega
  induction P with
  | nil => simp [body,pushLine,w]
  | cons Y P ih =>
    have y (s : ℕ) : f (pin u P+s)=pin (u+n) P+s := by unfold pin;rw [h _ (by omega)];omega
    have ft : f ∘ (fun x => if x=0 then u+span P+1 else u+span P+3+x) =
        (fun x => if x=0 then u+n+span P+1 else u+n+span P+3+x) := by
      funext x;simp only [Function.comp_apply];split <;> rw [h _ (by omega)] <;> omega
    rw [body,body,List.map_append,ih,attach,attach,List.map_append,List.map_map]
    congr 1
    congr 1
    · simp only [spike,duo,cap,pushLine,List.map_cons,List.map_nil,List.map_append,w,y 1,y 2,
        show f (pin u P)=_ from y 0,Nat.add_zero]
    apply List.map_congr_left
    intro t _
    change pushLine f (pushLine (fun x => if x=0 then u+span P+1 else u+span P+3+x) t) = _
    simp only [pushLine,List.map_map,ft];rfl

theorem body_series (a b u : ℕ) (P : Trail) (l : V.length=u) (ab : a < b) (bu : b ≤ u) (Y : Diagram) (n : ℕ) :
    series (V ++ body a b u P) (attach (u+span P) (spike a b u (pin u P)) Y) n =
      V ++ body a b u (List.replicate n Y ++ P) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : span (List.replicate n Y ++ P) = span P + n * (3+Y.length) := by
      clear ih
      induction n with
      | zero => simp
      | succ n g => rw [List.replicate_succ,List.cons_append,span,g,Nat.succ_mul];omega
    rw [series,ih,List.replicate_succ,List.cons_append,body,←List.append_assoc,tile,List.length_append,l,body_len]
    have sz : (attach (u+span P) (spike a b u (pin u P)) Y).length=3+Y.length := by simp [attach,spike,duo];omega
    rw [sz,Forest.attach_slide le_rfl,h,←Nat.add_assoc]
    let f := TR.slide (u+span P+1) (3+Y.length) n
    have fa : f a = a := if_pos (by omega)
    have fb : f b = b := if_pos (by omega)
    have fu : f (u+1) = u+1 := if_pos (by have := span_pos P;omega)
    have ft (s : ℕ) : f (pin u P+s) = u+(span P+n*(3+Y.length))+1+s := by
      unfold f TR.slide pin;rw [if_neg (by omega)];omega
    have ee : (spike a b u (pin u P)).map (pushLine f) = spike a b u (u+(span P+n*(3+Y.length))+1) := by
      simp only [spike,duo,cap,List.map_append,List.map_cons,List.map_nil,pushLine,fa,fb,fu,ft 1,ft 2,
        show f (pin u P)=_ from ft 0,Nat.add_zero]
    rw [ee,show pin u (List.replicate n Y ++ P)=_ from congrArg (fun m => u+m+1) h]

#print axioms relocate
#print axioms body_series
end
end OrdinalBridge.TbmsLower.Higher.Multi.More
