module

public import CubicHP.Model

/-! The binary coloring is determined by word indices up to one
    global flip. No parity label is attached to the lattice input. -/
@[expose] public section
namespace CubicHP

def level (x : Site) := x.1 + x.2.1 + x.2.2

theorem level_adj {x y : Site} (a : Adj x y) :
    level y = level x + 1 ∨ level y = level x - 1 := by
  have unit : ∀ v ∈ dirs, level v = 1 ∨ level v = -1 := by decide
  have h := unit _ a
  simp only [level,Prod.fst_sub,Prod.snd_sub] at h ⊢
  omega

def Fold.phase {w : Word} (f : Fold w) (i : Idx w) :=
  (level (f.pos i) - (i.val : ℤ)) % 2

theorem Fold.phase_change {w : Word} (f : Fold w) {i j : Idx w}
    (eq : i.val+1 = j.val) : f.phase i = f.phase j := by
  have := level_adj (f.step i j eq)
  unfold phase
  omega

theorem Fold.phase_zero {w : Word} (f : Fold w) (i : Idx w) (z : Idx w)
    (hz : z.val = 0) : f.phase i = f.phase z := by
  induction e : i.val generalizing i with
  | zero => rw [Fin.ext (e.trans hz.symm)]
  | succ n ih =>
    let j : Idx w := ⟨n,by omega⟩
    have step : j.val + 1 = i.val := e.symm
    exact (f.phase_change step).symm.trans (ih j rfl)

theorem Fold.phase_eq {w : Word} (f : Fold w) (i j : Idx w) : f.phase i = f.phase j := by
  let z : Idx w := ⟨0,Nat.zero_lt_of_lt i.isLt⟩
  exact (f.phase_zero i z rfl).trans (f.phase_zero j z rfl).symm

theorem Fold.parity {w : Word} (f : Fold w) (i j : Idx w) :
    level (f.pos i) % 2 = level (f.pos j) % 2 ↔ i.val % 2 = j.val % 2 := by
  have e := f.phase_eq i j
  unfold phase at e
  omega

theorem Fold.adj_parity {w : Word} (f : Fold w) {i j : Idx w}
    (a : Adj (f.pos i) (f.pos j)) : i.val % 2 ≠ j.val % 2 := by
  intro e
  have := (f.parity i j).mpr e
  have := level_adj a
  omega

end CubicHP
