module

public import SquareHP.Lateral

/-! Fill every even amount through twice the area parameter. Each
    excursion gets two private horizontal levels. -/
@[expose] public section
namespace SquareHP.Draw.Climb
variable {S : Site → Prop} {x y : ℤ} {k d q : ℕ}

theorem excursion (ok : ∀ a j, y ≤ j → j < y+2 → x ≤ a → a ≤ x+(k:ℤ) → S (a,j)) :
    Climb x y x 2 (2+2*k) S := by
  have u := across (a := x) (b := x+k) (y := y) (S := S)
    (fun a h => ok a y le_rfl (by omega) (by unfold Between at h; omega) (by unfold Between at h; omega))
  have v := across (a := x+k) (b := x) (y := y+1) (S := S)
    (fun a h => ok a (y+1) (by omega) (by omega)
      (by unfold Between at h; omega) (by unfold Between at h; omega))
  have c := u.join v
  rw [show 1+(x+(k:ℤ)-x).natAbs+(1+(x-(x+k)).natAbs) = 2+2*k by omega] at c
  exact c

theorem pack (capacity : k ≤ q*d)
    (ok : ∀ a j, y ≤ j → j < y+2*(q:ℤ) → x ≤ a → a ≤ x+(d:ℤ) → S (a,j)) :
    Climb x y x (2*q) (2*q+2*k) S := by
  induction q generalizing k y with
  | zero =>
    have eq : k = 0 := by simpa using capacity
    rw [eq]
    exact rise x y 0 (by intro j lo hi; omega)
  | succ q ih =>
    rw [Nat.succ_mul] at capacity
    let u := min k d
    have h : k-u ≤ q*d := by unfold u; omega
    have a := excursion (x := x) (y := y) (k := u) (S := S)
      (fun i j lo hi l r => ok i j lo (by omega) l (by unfold u at r; omega))
    have b := ih (y := y+2) h (fun i j lo hi => ok i j (by omega) (by omega))
    have c := a.join b
    rw [show 2+2*q = 2*q.succ by omega,
      show 2+2*u+(2*q+2*(k-u)) = 2*q.succ+2*k by unfold u; omega] at c
    exact c

end SquareHP.Draw.Climb
