import R5KNextHeadCross
set_option autoImplicit false
noncomputable section
namespace R5KNextHead
open R5KLowerRestart R5KLowerRestart.Inner BTBMS Ordinal
open R5KFairOverflow R5KFairOverflow.Deep
open R5KFairSpan (trace head erase raw tower)
open R5KFairLevels (O)

open R5KFairCheckpoint (Pattern)
variable {n : Pattern 2} {U V W : Word} {F : Forest 0} {x : O}

def reset (F : Forest 0) : Forest 0 where
  fits _ t W := F.fits t t W
  high := fun _ _ _ => Nat.zero_le _
  move := by
    intro c t W b d f a
    have e := F.move (d:=d) f a
    rwa [QB.shift,if_pos a] at e

def fixed (F : Forest 0) : Forest 0 where
  fits c t W := c = t ∧ F.fits c t W
  high := fun _ _ _ => Nat.zero_le _
  move := by
    rintro c t W b d ⟨rfl,f⟩ a
    exact ⟨by rw [QB.shift,if_pos a],F.move f a⟩

abbrev bridge (n : Pattern 2) (F : Forest 0) := fixed (append (run n) (reset F))

theorem prefixGrowth (n : Pattern 2) (h : Growth F x) : Growth (bridge n F) x := by
  induction h with
  | zero => exact .zero
  | lim l f cof _ ih => exact .lim l f cof ih
  | via s _ ih =>
    apply Growth.via _ ih
    rintro U W c t len pos le _ ⟨rfl,V,T,rfl,v,a⟩ g
    rw [← List.append_assoc] at g ⊢
    obtain ⟨Y,q,b,l⟩ := s (by simp; omega) (by omega) le_rfl (clear (by simp; omega)) a g
    exact ⟨_,⟨rfl,V,Y,rfl,v,q⟩,by rwa [← List.append_assoc],by rwa [← List.append_assoc]⟩
  | up s _ ih =>
    apply Growth.up _ ih
    rintro U W c t len pos le _ ⟨rfl,V,T,rfl,v,a⟩ g
    rw [← List.append_assoc] at g ⊢
    obtain ⟨Y,R,q,⟨P,B,p,rfl⟩,b,l⟩ := s (by simp; omega) (by omega) le_rfl (clear (by simp; omega)) a g
    obtain ⟨A,u,z,d⟩ := cross len pos (readRun v) p (by decide : 0 < 1) b
    exact ⟨_,A,⟨rfl,V,Y,rfl,v,q⟩,u,by rwa [← List.append_assoc],by rw [← List.append_assoc]; exact d.trans l⟩

noncomputable def stack (n : Pattern 2) : ℕ → Forest 0
  | 0 => append (spare n) (gap 0)
  | k+1 => node 3 (bridge n (node 0 (append (gap 0) (stack n k))))

theorem stackGrowth {a : O} (h : Growth (strip n) a) (k : ℕ) :
    ∃ y, tower k (a+a) ≤ y ∧ Growth (stack n k) y := by
  induction k with
  | zero => exact ⟨_,le_rfl,.via (Deep.tail _ _) (.via (twice _) (h.add h))⟩
  | succ k ih =>
    obtain ⟨y,l,ih⟩ := ih
    have u := grow 0 ((Growth.zero (P:=gap 0)).add ih)
    rw [theta,one_mul,zero_add] at u
    have r := grow 3 (prefixGrowth n u)
    exact ⟨_,((isNormal_opow one_lt_omega0).strictMono.monotone l).trans
      ((normal (pos 3)).strictMono.id_le _),r⟩
end R5KNextHead
