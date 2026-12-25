module
public import TriAPX.Family

/-! The two ordinary frames of Section 5 use bases 0 and 32. Instantiate
the prescribed pitch, clearance and label function at arbitrary bank size. -/
@[expose] public section
namespace TriAPX.Slots
namespace Family
variable {k b : ℕ}

def tag (b k r : ℕ) : ℕ := b + 8*(group k r).val + num k r % 8 + 1

theorem limits (b k r : ℕ) : b < tag b k r ∧ tag b k r ≤ b+32 := by
  unfold tag
  omega

theorem pattern (b : ℕ) (d : Fin 4) (i : Fin k) :
    tag b k (physical d i) = b + 8*d.val + i.val%8 + 1 := by
  rw [tag,(recover d i).1,(recover d i).2]

def rack (k : ℕ) (small : b ≤ 32) : Rack k 35600 where
  pos := by decide
  mount r p :=
    ⟨tag b k r,p,by have := limits b k r; omega,by have := limits b k r; omega⟩

def unit (live : 0 < k) (small : b ≤ 32) {R : ℤ} (room : 100*spanBudget k 35600 ≤ R) :
    Outer k 35600 where
  rack := rack k small
  live := live
  S := ⟨R,100*spanBudget k 35600,axis (10*35600) (14*k),0,
    by unfold spanBudget; omega,le_rfl,by unfold axis; omega,by
      have := slot_limit (by omega : 14*k < 16*k) (by decide : (1 : ℤ) ≤ 35600)
      rw [abs_eq_max_neg] at this
      omega⟩
  width := rfl
  scale := rfl

theorem tagged (live : 0 < k) (small : b ≤ 32) {R : ℤ} (room : 100*spanBudget k 35600 ≤ R)
    (r : Fin (4*k)) : (unit live small room).rack.markSize r = tag b k r := by
  change (tag b k r : ℤ).toNat = _
  simp

end Family
open Family
variable {k b : ℕ} {T : ℤ} {α : Type}

structure Ordinary (B : Triples α) (k : ℕ) where
  T : ℤ
  A : Outer k T
  base : ℕ
  tagged : ∀ r : Fin (4*k), A.rack.markSize r = tag base k r
  I : A.frameText.Insert B
  forward : I.rev = false
  privateTags : ∀ z, base < B.tag z → B.tag z ≤ base+32 → ∃ a, z = I.key a

namespace Ordinary
variable {B : Triples α} (U : Ordinary B k)

def key (d : Fin 4) (back : Bool) (i : Fin k) := U.I.key (physical d i,back)

theorem label (d : Fin 4) (back : Bool) (i : Fin k) :
    B.tag (U.key d back i) = U.base + 8*d.val + i.val%8 + 1 := by
  rw [key,U.I.tag]
  change U.A.rack.markSize (physical d i) = _
  rw [U.tagged,pattern]

theorem only (d : Fin 4) (i : Fin k) (z : α) (e : B.tag (U.key d false i) = B.tag z) :
    ∃ j, z = U.key d false j ∨ z = U.key d true j := by
  rw [U.label] at e
  obtain ⟨⟨r,v⟩,rfl⟩ := U.privateTags z (by omega) (by omega)
  obtain ⟨c,j,rfl⟩ := exhaustive r
  change _ = B.tag (U.key c v j) at e
  rw [U.label] at e
  have : c = d := Fin.ext (by omega)
  subst c
  exact ⟨j,by cases v <;> simp [key]⟩

end Ordinary
end TriAPX.Slots
