module
public import TriAPX.CellTime

/-! Positive routing margins relative to a nominal gate's bottom
edge. All offsets include the same factor 100000 as in Trial. -/
@[expose] public section
namespace TriAPX

def bottomStart (M : ℤ) (bit : Bool) := if bit then (0 : ℤ) else -100000*M

def clearAt (M : ℤ) (bit : Bool) (x d : ℤ) :=
  x+d ≤ bottomStart M bit ∨ bottomStart M bit+100000*M+d ≤ x

def phaseApart (M p q : ℤ) := p+200000*M ≤ q ∨ q+200000*M ≤ p

theorem variable_clear {M p q : ℤ} {bit sign : Bool}
    (ok : (p = q ∧ bit = sign) ∨ phaseApart M p q) :
    clearAt M bit (literalTime M p sign-q) (25000*M) := by
  cases bit <;> cases sign <;> simp [phaseApart,clearAt,literalTime,bottomStart] at ok ⊢ <;> omega

theorem other_clear {M p q : ℤ} (bit sign : Bool)
    (apart : phaseApart M p q) : clearAt M bit (literalTime M p sign-q) (75000*M) := by
  cases bit <;> cases sign <;> simp [phaseApart,clearAt,literalTime,bottomStart] at apart ⊢ <;> omega

theorem release_inside {M p : ℤ} (pos : 0 < M) {bit sign : Bool} (bad : bit ≠ sign) :
    bottomStart M bit+25000*M ≤ literalTime M p sign-p ∧
    literalTime M p sign-p ≤ bottomStart M bit+75000*M := by
  cases bit <;> cases sign <;> simp [bottomStart,literalTime] at bad ⊢ <;> omega

theorem advancing_clear {M p q : ℤ} (pos : 0 < M) (k : Fin 23)
    (ok : p = q ∨ phaseApart M p q) :
    clearAt M true (p+advanceTime M k.val-q) (4000*M) := by
  unfold phaseApart at ok
  simp only [clearAt,bottomStart,ite_true,advanceTime]
  omega

theorem short_clear (M : ℤ) : clearAt M true (-1000*M) (1000*M) := by
  simp only [clearAt,bottomStart,ite_true]
  omega

/-- A release and a full test with the same gate and phase
convention cannot demand the same cell. -/
theorem separate_cells {M x y : ℤ} {bit : Bool}
    (full : clearAt M bit x (1000*M))
    (release : bottomStart M bit+25000*M ≤ y ∧ y ≤ bottomStart M bit+75000*M) :
    26000*M ≤ |x-y| := by
  unfold clearAt at full
  rw [abs_eq_max_neg]
  omega

end TriAPX
