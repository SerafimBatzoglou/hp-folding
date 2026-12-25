module

public import FccHP.NoFlip

/-! The length alphabet and the exact six-type guard used in SEVEN. -/
@[expose] public section
namespace FccHP

structure Alphabet (q k M : ℕ) where
  width : Fin q → ℕ
  distinct : Function.Injective width
  lower : ∀ i, k ≤ width i
  upper : ∀ i, 2*width i ≤ M
  large : 5000 ≤ k
  narrow : M+4 < 4*k
  optional : Tag q → Prop
  guard : Tag.Guard optional

namespace Alphabet
variable {q k M : ℕ} (L : Alphabet q k M)

abbrev half (x : Tag q) := L.width x.label

include L in
theorem bounds : 2*k ≤ M := by
  let i : Fin q := ⟨0,by have := L.guard.size; omega⟩
  have := L.lower i
  have := L.upper i
  omega

theorem unequal (x : Tag q) : L.half x ≠ L.half x.flip :=
  fun e => Tag.label_ne L.guard.size x (L.distinct e)

theorem normal_ne (x : Tag q) : L.half x ≠ L.half x.target :=
  fun e => Tag.target_ne L.guard.size x (L.distinct e)

def designated (x : Tag q) := x.idx.val % 6 = if x.plus then 4 else 0

theorem six_guard (size : 16 ≤ q) (six : q % 6 = 0) : Tag.Guard (@designated q) := by
  refine ⟨size,by omega,?_,?_,?_⟩
  · intro a h
    unfold designated at h
    split at h <;> omega
  · rintro ⟨i,s⟩ h g
    cases s <;> simp [designated,Tag.flip] at h g <;> omega
  · rintro ⟨i,s⟩ h
    have := Tag.up_value i
    have := Tag.up_value (Tag.up i)
    have := Tag.down_value i
    have := Tag.down_value (Tag.down i)
    cases s <;> simp [designated,Tag.flip,Tag.Free,Tag.next] at h ⊢ <;> omega

abbrev period (w : ℕ) := 216*w
abbrev base (w : ℕ) := 5000+10*period w
abbrev cap (w : ℕ) := 2*(base w+period w)

def seven (w : ℕ) (bits : 0 < w) : Alphabet (period w) (base w) (cap w) where
  width i := base w+i.val
  distinct := by intro i j e; dsimp only at e; omega
  lower := by intro i; omega
  upper := by intro i; unfold cap; omega
  large := by unfold base; omega
  narrow := by unfold cap base; omega
  optional := designated
  guard := six_guard (by unfold period; omega) (by unfold period; omega)

end Alphabet
end FccHP
