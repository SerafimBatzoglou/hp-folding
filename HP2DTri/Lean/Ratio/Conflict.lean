module
public import Ratio.Steps

/-! The endpoint-aware conflict bound holds before any trimming. -/
@[expose] public section
namespace Ratio.Fold
open Letter Finset

variable {w : Word} (f : Fold w)

def point (i : ℕ) : Site := if h : i < w.length then f.pos ⟨i,h⟩ else 0

theorem point_eq {i : ℕ} (h : i < w.length) : f.point i = f.pos ⟨i,h⟩ := by
  simp [point,h]

theorem point_inj {i j : ℕ} (hi : i < w.length) (hj : j < w.length)
    (e : f.point i = f.point j) : i = j := by
  rw [f.point_eq hi,f.point_eq hj] at e
  exact congrArg Fin.val (f.avoid e)

def dart (i : ℕ) : Dart :=
  if f.point i ∈ f.black then (f.point i,f.point (i+1) - f.point i)
  else (f.point (i+1),f.point i - f.point (i+1))

theorem dart_mem (i : ℕ) (h : i ∈ steps cross w) : f.dart i ∈ boundary f.black := by
  obtain ⟨hi,a⟩ := mem_steps.mp h
  have h₀ : i < w.length := by omega
  have adj : Adj (f.point i) (f.point (i+1)) := by
    rw [f.point_eq h₀,f.point_eq hi]
    exact f.step _ _ rfl
  have b : f.point i ∈ f.black ↔ w[i] = H := by
    rw [f.point_eq h₀,pos_black,mem_hs]; rfl
  have c : f.point (i+1) ∈ f.black ↔ w[i+1] = H := by
    rw [f.point_eq hi,pos_black,mem_hs]; rfl
  rw [mem_boundary,dart]
  split
  · exact ⟨by assumption,adj,by
      simp only [add_sub_cancel, c]
      simp only [cross,decide_eq_true_eq] at a
      exact fun hb => a ((b.mp (by assumption)).trans hb.symm)⟩
  · have e : f.point (i+1) ∈ f.black := by
      rw [c]
      have ne : w[i] ≠ H := mt b.mpr (by assumption)
      cases p : w[i] <;> cases q : w[i+1] <;> simp_all [cross]
    exact ⟨e,adj.symm,by simp only [add_sub_cancel]; assumption⟩

theorem dart_sides (i : ℕ) :
    ((f.dart i).1 = f.point i ∧ (f.dart i).1 + (f.dart i).2 = f.point (i+1)) ∨
    ((f.dart i).1 = f.point (i+1) ∧ (f.dart i).1 + (f.dart i).2 = f.point i) := by
  unfold dart
  split <;> simp

theorem dart_inj : Set.InjOn f.dart (steps cross w) := by
  intro i hi j hj e
  obtain ⟨ai,_⟩ := mem_steps.mp hi
  obtain ⟨aj,_⟩ := mem_steps.mp hj
  have s := f.dart_sides i
  rw [e] at s
  rcases s with ⟨l,r⟩|⟨l,r⟩ <;> rcases f.dart_sides j with ⟨a,b⟩|⟨a,b⟩ <;>
    have := f.point_inj (by omega) (by omega) (l.symm.trans a) <;>
    have := f.point_inj (by omega) (by omega) (r.symm.trans b) <;> omega

theorem dart_adjacent (i : ℕ) (hi : i ∈ steps cross w) (j : ℕ) (hj : j ∈ steps cross w)
    (e : turn f.black (f.dart i) = f.dart j) : i ≤ j+1 ∧ j ≤ i+1 := by
  obtain ⟨ai,_⟩ := mem_steps.mp hi
  obtain ⟨aj,_⟩ := mem_steps.mp hj
  have s := shared f.black (f.dart i)
  rw [e] at s
  rcases f.dart_sides i with ⟨l,r⟩|⟨l,r⟩ <;> rcases f.dart_sides j with ⟨a,b⟩|⟨a,b⟩ <;>
    rcases s with u|u
  all_goals
    first
    | have := f.point_inj (by omega) (by omega) (a.symm.trans (u.trans l)); omega
    | have := f.point_inj (by omega) (by omega) (b.symm.trans (u.trans r)); omega

theorem conflict :
    2 * f.score + 2 * (steps joined w).card + 2 * (steps cross w).card ≤
      6 * w.count H + (centers (steps cross w)).card := by
  have a := turn_count f.dart_mem f.dart_inj f.dart_adjacent
  have s := f.score_identity
  rw [bonds_card, hs_count] at s
  omega

end Ratio.Fold
