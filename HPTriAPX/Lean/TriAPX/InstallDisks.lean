module
public import TriAPX.ClearSlots

/-! Convert integer disk starts to an actual insert. Independent
levels need separation. Within each level we use strict reverse order. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable {P : Dimensions} {C : P.D.Catalog}

theorem Lane.extraNonneg (x : C.Id) : 0 ≤ Lane.excess P x := by
  have := P.terminal
  have := C.large x.1 x.2
  have := C.length x
  have t := pow_le_pow_right₀ (show 1 ≤ C.radius x.1 x.2 by omega)
    (by decide : 1 ≤ (2 : ℕ))
  rw [pow_one] at t
  unfold excess
  omega

namespace Rail
variable {R : Rail P} {a : C.Id → ℤ}

structure Located (R : Rail P) {C : P.D.Catalog} (a : C.Id → ℤ) : Prop where
  slot : ∀ x, R.Slot (a x) (a x+(C.text x).s)
  levels : ∀ x y, x.1 ≠ y.1 →
    a x+(C.text x).s ≤ a y ∨ a y+(C.text y).s ≤ a x
  order : ∀ h (i j : Fin (C.count h)), i.val < j.val →
    a ⟨h,j⟩+(C.text ⟨h,j⟩).s < a ⟨h,i⟩

namespace Located
variable (h : R.Located a)
include h

theorem inside (x : C.Id) : 0 ≤ a x ∧ a x+(C.text x).s ≤ R.cut :=
  R.slotRange (h.slot x)

theorem apart (x y : C.Id) (ne : x ≠ y) :
    a x+(C.text x).s ≤ a y ∨ a y+(C.text y).s ≤ a x := by
  by_cases z : x.1 = y.1
  · obtain ⟨l,i⟩ := x
    obtain ⟨m,j⟩ := y
    change l = m at z
    subst m
    rcases lt_trichotomy i j with u|u|u
    · exact Or.inr (h.order l i j u).le
    · subst i; contradiction
    exact Or.inl (h.order l j i u).le
  exact h.levels x y z

variable (dir : C.Id → Bool)

def U : R.J.Disks C where
  palette := P.palette
  first x := (a x).toNat
  facing := dir
  fits x := by
    change (a x).toNat + _ ≤ R.finish.toNat
    have := h.inside x
    have := R.finalRange false
    omega
  clear b x := by
    have := h.inside x
    have := R.clear (h.slot x) b
    omega
  separate x y ne := by
    have := h.inside x
    have := h.inside y
    have := h.apart x y ne
    omega
  ordered l i j lt := by
    have := h.inside ⟨l,i⟩
    have := h.inside ⟨l,j⟩
    have := h.order l i j lt
    omega

theorem read (x : C.Id) : ((h.U dir).first x : ℤ) = a x :=
  Int.toNat_of_nonneg (h.inside x).1

theorem early (x : C.Id) : (h.U dir).first x+(C.text x).s ≤ R.cut.toNat := by
  have := h.read dir x
  have := h.inside x
  omega

theorem link (i : Fin P.N) (x : C.Id) (e : a x = R.enter i) :
    P.Linked (h.U dir) i x := by
  unfold Linked
  rw [h.read,e,R.reading]
  change R.enter i = R.tick true i + 1 - 1 + 2*P.stripWidth true i + 10 + (P.T-1) + 10
  rw [(R.supplyEq (i := i) (f := true) i.isLt).2.2,enter]
  ring

theorem precedes (i : Fin P.N) (x : C.Id) (e : a x = R.enter i)
    (len : ((C.text x).s : ℤ) = R.gateLen i) (f : Bool) :
    (h.U dir).first x+(C.text x).s ≤ R.J.data.pos (P.firstTurn f) := by
  have := (h.read dir x).trans e
  have := R.beforeBase i.isLt
  have := R.first f
  omega

end Located
end Rail
end TriAPX.Patch.Dimensions
