module

public import CubicHP.WireSplice

/-! Stable wire numbers for the exact dependent circuit. Each row reads only earlier wires. -/
@[expose] public section
namespace CubicHP.Wires.Layout

open Clause Amplify
variable {n : ℕ}

/-- Number wires from the first input to the last gate. An old wire keeps its number. -/
def slot (i : Fin n) := n - (i.val + 1)

@[simp] theorem old (i : Fin n) : slot i.succ = slot i := by
  simp only [slot,Fin.val_succ]
  omega

@[simp] theorem fresh (n : ℕ) : slot (0 : Fin (n+1)) = n := by simp [slot]

structure Row where
  left : ℕ
  right : ℕ
  op : Bit → Bit → Bit

structure Block where
  rows : List Row
  out : ℕ

def row (g : Amplify.Gate n) : Row := ⟨slot g.left, slot g.right, g.op⟩

def front (l : List Row) (b : Block) : Block := ⟨l ++ b.rows,b.out⟩

@[simp] theorem front_nil (b : Block) : front [] b = b := by simp [front]

theorem front_add (l r : List Row) (b : Block) :
    front l (front r b) = front (l ++ r) b := by simp [front]

def lower : {n : ℕ} → Circuit n → Block
  | _, .out i => ⟨[],slot i⟩
  | _, .gate g r => front [row g] (lower r)

theorem size (c : Circuit n) : (lower c).rows.length = c.gates := by
  induction c with
  | out i => rfl
  | gate g r ih => simp only [lower,front,List.singleton_append,List.length_cons,ih,Circuit.gates]

theorem terminal (c : Circuit n) : (lower c).out < n+c.gates := by
  induction c with
  | out i =>
    have := i.isLt
    simp only [lower,slot,Circuit.gates]
    omega
  | gate g r ih =>
    simp only [lower,front,Circuit.gates]
    omega

theorem earlier (c : Circuit n) (j : ℕ) (g : Row) (e : (lower c).rows[j]? = some g) :
    g.left < n+j ∧ g.right < n+j := by
  induction c generalizing j with
  | out i => simp [lower] at e
  | gate a r ih =>
    cases j with
    | zero =>
      simp only [lower,front,List.singleton_append,List.getElem?_cons_zero,Option.some.injEq] at e
      subst g
      have := a.left.isLt
      simp only [row,slot]
      omega
    | succ j =>
      have h := ih j e
      omega

end CubicHP.Wires.Layout
