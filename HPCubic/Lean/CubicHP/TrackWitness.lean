module

public import CubicHP.TrackAdjacentTime

/-! Build a finite contact certificate from right to left. Consecutive
pairs in the certificate must increase lexicographically. An optional
pair has no obligations when its flag is off except for the order. -/
@[expose] public section
namespace CubicHP.Ratio.Weave
open Arm
noncomputable section

def Witnesses (f : Line) (d : ℕ) (H : ℕ → Prop) (k a b : ℕ) :=
  ∃ E : Finset Edge, k ≤ E.card ∧ ∀ e ∈ E, Hit f d H e ∧
    (a < e.1 ∨ a = e.1 ∧ b ≤ e.2)

namespace Witnesses
variable {f : Line} {d k a b i j : ℕ} {H : ℕ → Prop}

theorem empty (f : Line) (d : ℕ) (H : ℕ → Prop) : Witnesses f d H 0 (d+1) 0 :=
  ⟨∅,Nat.zero_le _,by simp⟩

theorem wins (v : Witnesses f d H k a b) {n : ℕ} (l : n ≤ k) : Wins f d H n := by
  obtain ⟨E,c,p⟩ := v
  exact ⟨E,l.trans c,fun e x => (p e x).1⟩

theorem prepend (v : Witnesses f d H k a b) (l : i < a ∨ i = a ∧ j < b)
    (p : Hit f d H (i,j)) : Witnesses f d H (k+1) i j := by
  obtain ⟨E,c,h⟩ := v
  have n : (i,j) ∉ E := by
    intro t
    have m : a < i ∨ a = i ∧ b ≤ j := (h (i,j) t).2
    omega
  refine ⟨insert (i,j) E,by rw [Finset.card_insert_of_notMem n]; omega,?_⟩
  intro e x
  rcases Finset.mem_insert.mp x with rfl|u
  · exact ⟨p,.inr ⟨rfl,le_rfl⟩⟩
  obtain ⟨r,m⟩ := h e u
  exact ⟨r,by omega⟩

theorem optional (v : Witnesses f d H k a b) (flag : Bool)
    (l : i < a ∨ i = a ∧ j < b) (p : flag → Hit f d H (i,j)) :
    Witnesses f d H (k+flag.toNat) i j := by
  cases flag
  · obtain ⟨E,c,h⟩ := v
    refine ⟨E,c,?_⟩
    intro e x
    obtain ⟨r,m⟩ := h e x
    exact ⟨r,by omega⟩
  exact v.prepend l (p rfl)

end Witnesses

theorem hit_intro {f : Line} {d i j : ℕ} {H : ℕ → Prop}
    (b : j ≤ d) (l : i+1 < j) (p : H i) (q : H j) (e : Adj (f i) (f j)) :
    Hit f d H (i,j) := ⟨b,l,p,q,e⟩

end
end CubicHP.Ratio.Weave
