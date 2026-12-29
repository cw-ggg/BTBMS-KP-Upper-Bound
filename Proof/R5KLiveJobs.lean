import R5KLiveRename
set_option autoImplicit false
noncomputable section
namespace R5KLiveKeys
open R5KLowerRestart R5KLowerRestart.Price R5KFullRoute
open OmegaY.PTO.Gap
variable {G : Stage} {i j b k n : ℕ} {p q : Price} {J : Job}

theorem paid_le (e : Paid G i j p) (h : FitsAt (i+1) q) (a : mark < q) (l : q ≤ p) :
    Paid G i j q := by
  obtain ⟨_,r,t,s,_⟩ := e
  exact ⟨h,_,t,l.trans s,a⟩

theorem renew (v : J.Valid G) (e : Paid G i j p) :
    Paid (Job.issue v) (J.old i) (J.old j) p := by
  obtain ⟨f,r,t,l,a⟩ := e
  have grow (x : ℕ) : x ≤ J.old x := J.old.strictMono.id_le _
  have le : r ≤ tag J.old r := by
    change r.key ≤ rename J.old r.key
    exact (unit _).symm.trans_le (rename_le grow _)
  exact ⟨f.mono (Nat.succ_le_succ (grow _)),_,Job.Issued.right t,l.trans le,a⟩

def request (i j : ℕ) (p : Price) (L : List Price) : Job := ⟨i,j,p,L.map fun q => (i,q)⟩

theorem valid (e : Paid G i j p) {L : List Price}
    (ok : ∀ q ∈ L, FitsAt (i+1) q ∧ mark < q ∧ q < p) : (request i j p L).Valid G := by
  have a : mark < p := by obtain ⟨_,_,_,_,a⟩ := e; exact a
  refine ⟨a,e,?_⟩
  intro r hr
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp hr
  obtain ⟨f,g,l⟩ := ok _ h
  exact ⟨paid_le e f g l.le,l⟩

theorem finite_support (L : List Price) : ∃ k, ∀ q ∈ L, FitsAt k q := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons p L ih =>
    obtain ⟨a,t⟩ := p.gen
    obtain ⟨k,h⟩ := ih
    refine ⟨a+k,?_⟩
    intro q m
    rcases List.mem_cons.mp m with rfl|m
    · exact Certificate.mono t (by omega)
    exact (h _ m).mono (by omega)

/-- 同一控制反复发空请求可为本次整张表腾出载体。最终一次把表列入新边。 -/
theorem spend (e : Paid G i j p) (ib : i ≤ b) (L : List Price)
    (ok : ∀ q ∈ L, mark < q ∧ q < p) (size : ℕ) :
    ∃ H x y, Drop G b H x ∧ size ≤ x ∧ x < y ∧ y < H.width ∧ ∀ q ∈ L, Paid H x y q := by
  obtain ⟨k,h⟩ := finite_support L
  suffices ∀ t, size + k ≤ i + t → ∃ H x y, Drop G b H x ∧ size ≤ x ∧ x < y ∧ y < H.width ∧
      ∀ q ∈ L, Paid H x y q from this (size+k) (by omega)
  intro t
  induction t generalizing G i j b with
  | zero =>
    intro enough
    have v : (request i j p L).Valid G := valid e fun q a =>
      ⟨(h _ a).mono (by omega),ok _ a⟩
    have ij := e.bounds.1
    have lt : i < (request i j p L).old b := by
      change i < QB.shift i (j-i) b
      rw [QB.shift,if_pos ib]; omega
    refine ⟨_,i,j,.wait v (.stop lt),by omega,ij,e.bounds.2.trans_le (Nat.le_add_right ..),?_⟩
    intro q a
    have m : (i,q) ∈ (request i j p L).req := List.mem_map.mpr ⟨q,a,rfl⟩
    exact ⟨(h _ a).mono (by omega),q,Job.Issued.ends m,le_rfl,(ok _ a).1⟩
  | succ t ih =>
    intro enough
    let J := request i j p []
    have v : J.Valid G := valid e (by simp)
    have grow : i < J.old i := by
      change i < QB.shift i (j-i) i
      have := e.bounds.1
      simp [QB.shift]; omega
    obtain ⟨H,x,y,d,u⟩ := ih (renew v e) (J.old.monotone ib) (by omega)
    exact ⟨H,x,y,.wait v d,u⟩

/-- 每步可以事后选不同长度的支撑与不同的实际生成史。 -/
theorem handles {Q : Declared.Order} (f : Row Q → Price)
    (bounds : ∀ x, mark < f x ∧ f x < Price.top)
    (inc : ∀ {x y}, Prior Q x y → f x < f y) : Handles Q := by
  refine ⟨fun x H i => ∃ j, Paid H i j (f x),?_,?_⟩
  · intro x
    have init : Paid initial 0 1 Price.top := FairRun.initial_paid
    obtain ⟨H,i,j,d,_,_,_,m⟩ := spend init (by decide : 0 ≤ 1) [f x] (by simpa using bounds x) 0
    exact ⟨H,i,d,j,m _ List.mem_cons_self⟩
  rintro x G i ⟨j,e⟩ _ y l
  obtain ⟨H,u,v,d,_,_,_,m⟩ := spend e le_rfl [f y] (by simp [(bounds y).1,inc l]) 0
  exact ⟨H,u,d,v,m _ List.mem_cons_self⟩
#print axioms handles
end R5KLiveKeys
