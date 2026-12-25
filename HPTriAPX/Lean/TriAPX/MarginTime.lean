module
public import TriAPX.SlotTime

/-! Actual lengths of the exit legs and their descending fans, with
the same orientation and port as the generated slot rack. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack Slots

variable {U R : Type} {k : U → R} {x : U → Tape}

theorem Signed.pick {I : Type} {j : U → I} (h : Selects k x j) (a : U → I → ℤ)
    (g : ∀ i, Signed k x (fun u => a u i)) : Signed k x (fun u => a u (j u)) :=
  ⟨h (fun u i => unary (a u i).toNat) (fun i => (g i).pos),
    h (fun u i => unary (-(a u i)).toNat) (fun i => (g i).neg)⟩

namespace Visit
variable {n i t : U → ℕ} {T m : U → ℤ}

theorem axisAt (a : Signed k x T) (b : Count k x i) :
    Signed k x (fun u => axis (10*T u) (i u)) :=
  ((Signed.nat b).sub (.const _ _ 3)).mul ((Signed.const _ _ 10).mul a)

theorem out (a : Signed k x m) (s : Bool) (j : ℕ) :
    Signed k x (fun u => Exit.outX (m u) s j) := by
  unfold Exit.outX
  cases Exit.corner s j
  · cases s
    · exact .const _ _ (-2)
    exact a.add (.const _ _ 5)
  · exact a.add (.const _ _ 2)
  · exact a.add (.const _ _ 4)
  exact a.add (.const _ _ 3)

theorem escape (a : Signed k x m) (p : ∀ u, 0 ≤ m u) (s : Bool) (c : Exit.Corner) :
    Signed k x (fun u => (Exit.escape (m u) (p u) s c).len) := by
  cases c
  · cases s
    · exact .const _ _ 3
    exact (((Signed.const _ _ (2+4-0)).add
      (((a.add (.const _ _ 5)).add (.const _ _ 1)).add (.const _ _ 2))).add
        (.const _ _ 4)).add (.const _ _ 2)
  · exact ((((a.add (.const _ _ 2)).sub (a.add (.const _ _ 1))).add
      (.const _ _ 0))).add (.const _ _ 2)
  · exact (((Signed.const _ _ (1+3-1)).add
      (((a.add (.const _ _ 4)).add (.const _ _ 1)).add (.const _ _ 1))).add
        (.const _ _ 3)).add (.const _ _ 2)
  exact ((((a.add (.const _ _ 3)).sub (a.add (.const _ _ 1))).add
    (.const _ _ 1))).add (.const _ _ 2)

variable {M : ∀ u, Mount (n u) (T u) (i u)} {b : U → Bool}

theorem margin (a : Count k x n) (scale : Signed k x T) (r : Count k x i)
    (tag : Signed k x (fun u => (M u).j)) (rear : Selects k x b) (o : Bool) :
    Signed k x (fun u => (M u).margin (b u) o) := by
  have s := small a r
  have choice := s.pair rear
  have t := choice.value (fun z => port z.1 z.2 o)
  have y := axisAt scale (slotAt a r t)
  have x₀ := axisAt scale (slotAt a r (.const _ _ 0))
  have m := ((Signed.const _ _ 2).mul tag).add (.const _ _ 2)
  have p := Signed.pick s (fun u j => Exit.outX (2*(M u).j+2) j 0) (fun j => out m j 0)
  have q := Signed.pick choice
    (fun u z => Exit.outX (2*(M u).j+2) z.1 (port z.1 z.2 o))
    (fun z => out m z.1 (port z.1 z.2 o))
  have leg := Signed.pick choice (fun u z => (Exit.leg (M u).label.le z.1 z.2 o).len)
    (fun z => escape m _ z.1 (Exit.corner z.1 (port z.1 z.2 o)))
  have h := ((Signed.const _ _ 20).mul scale).mul (Signed.nat (((Count.const _ _ 4).mul a).sub r))
  exact ((h.sub (.const _ _ 2)).add (y.sub ((x₀.sub p).add q))).add leg

end Visit
end TriAPX.Program
