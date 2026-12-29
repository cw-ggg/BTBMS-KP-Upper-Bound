import R5KVarySeedCross
/-! Support-parametric form of the strip construction of R5KNextHead. -/
set_option autoImplicit false
noncomputable section
namespace R5KVarySeed.Strip
open R5KLowerRestart R5KLowerRestart.Inner Ordinal
open R5KFairOverflow (Forest Low Root lowAppend append)
open R5KFairOverflow.Deep (Branch node gap Clear clear theta level normal pos fix first)
open R5KFairSpan (trace head tower scanHigh unshift)
open R5KLowerPrice.Bridge (blocks_next suffix shape RowAt)
open R5KFairLevels (O)
variable {r j i c t : ℕ} {U V W : Word} {R A Q P B : Row} {n m : Forest (r+2)}

variable {F : Forest r} {x : O}

def reset (F : Forest r) : Forest r where
  fits _ t W := F.fits t t W
  high := fun h => F.high h
  move := by
    intro c t W b d f a
    have e := F.move (d:=d) f a
    rwa [QB.shift,if_pos a] at e

def fixed (F : Forest r) : Forest r where
  fits c t W := c = t ∧ F.fits c t W
  high := fun h => F.high h.2
  move := by
    rintro c t W b d ⟨rfl,f⟩ a
    exact ⟨by rw [QB.shift,if_pos a],F.move f a⟩

abbrev bridge (n : Forest (r+2)) (F : Forest r) := fixed (append (run n) (reset F))

theorem prefixGrowth (n : Forest (r+2)) (h : Growth F x) : Growth (bridge n F) x := by
  induction h with
  | zero => exact .zero
  | lim l f cof _ ih => exact .lim l f cof ih
  | via s _ ih =>
    apply Growth.via _ ih
    rintro i U W c t len pos le _ ⟨rfl,V,T,rfl,v,a⟩ g
    rw [← List.append_assoc] at g ⊢
    obtain ⟨Y,q,b,l⟩ := s (by simp; omega) (by omega) le_rfl (clear (by simp; omega)) a g
    exact ⟨_,⟨rfl,V,Y,rfl,v,q⟩,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩
  | up s _ ih =>
    apply Growth.up _ ih
    rintro i U W c t len pos le _ ⟨rfl,V,T,rfl,v,a⟩ g
    rw [← List.append_assoc] at g ⊢
    obtain ⟨Y,R,q,⟨P,B,p,rfl⟩,b,l⟩ := s (by simp; omega) (by omega) le_rfl (clear (by simp; omega)) a g
    obtain ⟨A,u,z,d⟩ := cross len pos (readRun v) p (Nat.lt_succ_self r) b
    exact ⟨_,A,⟨rfl,V,Y,rfl,v,q⟩,u,by rwa [← List.append_assoc],by rw [← List.append_assoc]; exact d.trans l⟩

noncomputable def stack (j : ℕ) (n : Forest (r+2)) : ℕ → Forest r
  | 0 => append (spare j n) (gap r)
  | k+1 => node (j+1) (bridge n (node 0 (append (gap r) (stack j n k))))

theorem stackGrowth {a : O} (h : Growth (strip j n) a) (k : ℕ) :
    ∃ y, tower k (a+a) ≤ y ∧ Growth (stack j n k) y := by
  induction k with
  | zero => exact ⟨_,le_rfl,.via (tail _ _) (.via (twice _) (h.add h))⟩
  | succ k ih =>
    obtain ⟨y,l,ih⟩ := ih
    have u := grow 0 ((Growth.zero (P:=gap r)).add ih)
    rw [theta,one_mul,zero_add] at u
    have r := grow (j+1) (prefixGrowth n u)
    exact ⟨_,((isNormal_opow one_lt_omega0).strictMono.monotone l).trans
      ((normal (pos (j+1))).strictMono.id_le _),r⟩

end R5KVarySeed.Strip
