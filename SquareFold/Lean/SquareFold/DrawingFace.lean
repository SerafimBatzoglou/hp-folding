module

public import SquareFold.Collect
public import SquareFold.ReplayMoves

/-! Physical positions of the six interfaces and the region each
promises to leave free. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung

def flat (f : ℕ) := f < 4
def valid (f : ℕ) := f < 4 ∨ f = 6 ∨ f = 7
def west (f : ℕ) := f % 2 = 1
def east (f : ℕ) := 2 ≤ f

def left (f : ℕ) : Site := if f = 7 then (1,1) else (0,0)
def right (f : ℕ) : Site := if f = 6 then (0,1) else (1,0)

def free (f : ℕ) (p : Site) : Prop :=
  if f = 6 then 1 < p.2 ∨ (0 ≤ p.2 ∧ p.1 < 0)
  else if f = 7 then 1 < p.2 ∨ (0 ≤ p.2 ∧ 1 < p.1)
  else 0 < p.2 ∨ (p.2 = 0 ∧ ((west f ∧ p.1 < 0) ∨ (east f ∧ 1 < p.1)))

theorem rung (f : ℕ) : Adj (left f) (right f) := by
  unfold left right
  split_ifs <;> decide

theorem excludes_left (f : ℕ) : ¬ free f (left f) := by
  unfold free left
  split_ifs <;> simp

theorem excludes_right (f : ℕ) : ¬ free f (right f) := by
  unfold free right
  split_ifs <;> simp

theorem above (f : ℕ) {p : Site} (h : free f p) : 0 ≤ p.2 := by
  unfold free at h
  split_ifs at h <;> omega

theorem flat_free {f : ℕ} (hf : flat f) (p : Site) :
    free f p ↔ 0 < p.2 ∨ (p.2 = 0 ∧ ((west f ∧ p.1 < 0) ∨ (east f ∧ 1 < p.1))) := by
  unfold flat at hf
  rw [free,ite_eq_right (by omega : f ≠ 6),ite_eq_right (by omega : f ≠ 7)]

theorem flip_rules {f : ℕ} (h : valid f) :
    valid (Replay.flip f) ∧
    left (Replay.flip f) = reflect (right f) ∧
    right (Replay.flip f) = reflect (left f) ∧
    ∀ p, free (Replay.flip f) (reflect p) ↔ free f p := by
  unfold valid at h
  have cases : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=6 ∨ f=7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl <;>
    refine ⟨?_,by decide,by decide,fun p => ?_⟩ <;>
    simp [Replay.flip,free,reflect,west,east,valid] <;> omega

theorem weaken_bits {f g : ℕ} (h : f < 4) (bits : f &&& g = g) :
    g < 4 ∧ (west g → west f) ∧ (east g → east f) := by
  have hg : g ≤ f := by
    calc
      g = f &&& g := bits.symm
      _ ≤ f := Nat.and_le_left
  have e : ∀ i j : Fin 4, i.val &&& j.val = j.val →
      (west j.val → west i.val) ∧ (east j.val → east i.val) := by
    unfold west east
    decide +kernel
  exact ⟨by omega,e ⟨f,h⟩ ⟨g,by omega⟩ bits⟩

theorem weaker {f g : ℕ} (h : f = g ∨ (f < 4 ∧ f &&& g = g)) :
    left g = left f ∧ right g = right f ∧ ∀ p, free g p → free f p := by
  rcases h with rfl|⟨hf,b⟩
  · exact ⟨rfl,rfl,fun _ => id⟩
  obtain ⟨hg,w,e⟩ := weaken_bits hf b
  refine ⟨by unfold left; split_ifs <;> first | rfl | omega,
    by unfold right; split_ifs <;> first | rfl | omega,fun p => ?_⟩
  rw [flat_free hf,flat_free hg]
  exact fun a => a.imp_right (fun t => ⟨t.1,t.2.imp
    (fun q => ⟨w q.1,q.2⟩) (fun q => ⟨e q.1,q.2⟩)⟩)

end SquareFold.Drawing
