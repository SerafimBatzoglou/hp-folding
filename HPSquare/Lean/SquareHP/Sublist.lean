module

public import SquareHP.Tangent

/-! The full projected interval of each consecutive sublist is covered,
    with the same center height throughout, for both reading orders. -/
@[expose] public section
namespace SquareHP.Strip

def segment (r : ℕ → ℤ) (p : ℕ → Site) (v : Site) (l k : ℕ) (b : ℤ) : Section :=
  if v.1 = 1 then ⟨(p l).1-r l,(p k).1+r k,(p 0).2,b⟩
  else ⟨(p k).1-r k,(p l).1+r l,(p 0).2,b⟩

namespace Tangent
variable {n l k : ℕ} {r : ℕ → ℤ} {p : ℕ → Site} {v : Site} {Q Z e b : ℤ}
  (G : Tangent n r p v Q Z e) (a : Horizontal v)
include G a

theorem endpoints (h : l < n) (w : k < n) (b : ℤ) :
    (segment r p v l k b).lo =
      (if v.1 = 1 then (p 0).1-r 0+extent r l else (p 0).1+r 0-extent r (k+1)) ∧
    (segment r p v l k b).hi =
      (if v.1 = 1 then (p 0).1-r 0+extent r (k+1) else (p 0).1+r 0-extent r l) := by
  have u := G.start h
  have t := G.finish w
  rcases a with h|h <;> rw [h] at u t ⊢ <;> simp [segment,along] at u t ⊢ <;> omega

theorem length (h : l < n) (w : k < n) (b : ℤ) :
    (segment r p v l k b).hi-(segment r p v l k b).lo = extent r (k+1)-extent r l := by
  obtain ⟨u,t⟩ := G.endpoints a h w b
  rw [u,t]
  split <;> omega

theorem within (h : l < n) (w : k < n) (b : ℤ) :
    -e ≤ (segment r p v l k b).lo ∧ (segment r p v l k b).hi ≤ Q+e := by
  have u := G.fits l h
  have t := G.fits k w
  unfold Fits at u t
  rcases a with h|h <;> rw [h] <;> simp [segment] <;> omega

theorem cover (size : n ≤ 30) (le : l ≤ k) (h : k < n)
    (rad : ∀ j, l ≤ j → j ≤ k → b ≤ r j) : (segment r p v l k b).Covered n r p := by
  induction k, le using Nat.le_induction with
  | base =>
    refine ⟨size,fun x u w => ⟨l,h,?_,?_,?_⟩⟩
    · have t := G.level a h
      unfold segment
      split <;> exact t
    · unfold segment
      split <;> exact rad l le_rfl le_rfl
    · unfold segment at u w
      split at u <;> rename_i m <;> simp only [m,↓reduceIte] at w <;> exact ⟨u,w⟩
  | succ k le ih =>
    have c := ih (by omega) (fun j u w => rad j u (by omega))
    refine ⟨size,?_⟩
    intro x u w
    have m := G.step k h
    by_cases old : (segment r p v l k b).lo ≤ x ∧ x < (segment r p v l k b).hi
    · obtain ⟨j,t,y,f,g⟩ := c.2 x old.1 old.2
      refine ⟨j,t,?_,?_,g⟩
      all_goals unfold segment at *; split_ifs at * <;> assumption
    refine ⟨k+1,h,?_,?_,?_⟩
    · have t := G.level a h
      unfold segment
      split <;> exact t
    · unfold segment
      split <;> exact rad (k+1) (by omega) le_rfl
    · rcases a with z|z <;> rw [z] at m u w old <;>
        simp [segment,m,shift] at u w old ⊢ <;> omega

end Tangent
end SquareHP.Strip
