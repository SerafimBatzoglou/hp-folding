module
public import TriAPX.LevelCounts

/-! Determine the palette entry at a global disk index by counting
its position within the increasing list of disks of the same level. -/
@[expose] public section
namespace TriAPX
open Finset

structure Coloring (n : ℕ) where
  t : ℕ
  p : ℕ
  pos : 0 < p
  level : Fin n → Fin t

namespace Coloring
variable {n : ℕ} (C : Coloring n)

def members (j : Fin C.t) := fiberAt C.level j
def enum (j : Fin C.t) := (C.members j).orderIsoOfFin rfl
def index (j : Fin C.t) (i : Fin (C.members j).card) := (C.enum j i).val

theorem increasing (j : Fin C.t) : StrictMono (C.index j) :=
  fun _ _ h => (C.enum j).strictMono h

theorem owner (j : Fin C.t) (i : Fin (C.members j).card) : C.level (C.index j i) = j :=
  inFiber.mp (C.enum j i).property

theorem covers {j : Fin C.t} {i : Fin n} (h : C.level i = j) :
    ∃ k, C.index j k = i :=
  ⟨(C.enum j).symm ⟨i,inFiber.mpr h⟩,congrArg Subtype.val
    ((C.enum j).apply_symm_apply ⟨i,inFiber.mpr h⟩)⟩

def rankAt (j : Fin C.t) (x : Fin n) :=
  if h : x ∈ C.members j then ((C.enum j).symm ⟨x,h⟩).val else 0

theorem rankIndex (j : Fin C.t) (i : Fin (C.members j).card) :
    C.rankAt j (C.index j i) = i.val := by
  rw [rankAt,index,dite_eq_left (C.enum j i).property]
  exact congrArg Fin.val ((C.enum j).symm_apply_apply i)

def rank (x : Fin n) := C.rankAt (C.level x) x

def code (x : Fin n) : Fin (C.t*C.p+1) :=
  ⟨(C.level x).val*C.p+C.rank x%C.p+1,by
    have g := Nat.mul_le_mul_right C.p (C.level x).isLt
    rw [Nat.succ_mul] at g
    have := Nat.mod_lt (C.rank x) C.pos
    omega⟩

def paint (x : ℕ) : Fin (C.t*C.p+1) :=
  if h : x < n then C.code ⟨x,h⟩ else ⟨0,by omega⟩

theorem equal {x y : Fin n} (e : C.paint x.val = C.paint y.val) :
    C.level x = C.level y ∧ C.rank x%C.p = C.rank y%C.p := by
  simp only [paint,dite_eq_left x.isLt,dite_eq_left y.isLt] at e
  change C.code x = C.code y at e
  have u := congrArg Fin.val e
  simp only [code] at u
  have := Nat.mod_lt (C.rank x) C.pos
  have := Nat.mod_lt (C.rank y) C.pos
  rcases lt_trichotomy (C.level x).val (C.level y).val with l|l|l
  · have h := Nat.mul_le_mul_right C.p l
    rw [Nat.succ_mul] at h
    omega
  · rw [l] at u
    exact ⟨Fin.ext l,by omega⟩
  have h := Nat.mul_le_mul_right C.p l
  rw [Nat.succ_mul] at h
  omega

theorem repeatAt {j : Fin C.t} {a b : Fin (C.members j).card} (lt : a.val < b.val)
    (e : C.paint (C.index j a).val = C.paint (C.index j b).val) :
    ∃ k, b.val = a.val+k*C.p := by
  have h := (C.equal e).2
  simp only [rank,C.owner,C.rankIndex] at h
  have u := Nat.mod_add_div a.val C.p
  have v := Nat.mod_add_div b.val C.p
  have m : a.val/C.p ≤ b.val/C.p := Nat.div_le_div_right lt.le
  refine ⟨b.val/C.p-a.val/C.p,?_⟩
  rw [Nat.mul_comm _ C.p,Nat.mul_sub]
  omega

end Coloring
end TriAPX
