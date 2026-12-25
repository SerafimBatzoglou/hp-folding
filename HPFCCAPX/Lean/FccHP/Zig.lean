module

public import FccHP.Prints

/-! The two alternating strings (PH)^n and (HP)^n, including their
literal reversal relation and their parity at every index. -/
@[expose] public section
namespace FccHP
open Letter
variable {w u v : Word} {i j : Idx w} {o n m k r s M q : ℕ}
  {L : Alphabet q k M} {a t : Tag q}

def Letter.swap : Letter → Letter
  | H => P
  | P => H

@[simp] theorem Letter.swap_swap (c : Letter) : c.swap.swap = c := by cases c <;> rfl

def zig (c : Letter) (r : ℕ) := if r%2 = 0 then c else c.swap

def pairs (c : Letter) (n : ℕ) : Word :=
  List.ofFn (fun i : Fin (2*n) => zig c i.val)

@[simp] theorem pairs_length (c : Letter) (n : ℕ) : (pairs c n).length = 2*n := by
  simp [pairs]

theorem pairs_read (c : Letter) (n : ℕ) (i : Idx (pairs c n)) :
    (pairs c n).get i = zig c i.val := by
  rw [List.get_eq_getElem]
  simp [pairs]

theorem pairs_reverse (c : Letter) (n : ℕ) : (pairs c n).reverse = pairs c.swap n := by
  apply List.ext_getElem
  · simp
  intro i l h
  rw [List.getElem_reverse]
  simp only [pairs,List.length_ofFn,List.getElem_ofFn]
  simp only [pairs_length] at h
  unfold zig
  split <;> split <;> first | rfl | exact (Letter.swap_swap c).symm | omega

theorem Prints.zig_at {c : Letter} (g : Prints w o (pairs c n))
    (bound : r < 2*n) (e : i.val = o+r) : w.get i = zig c r :=
  (g.read i ⟨r,by simpa using bound⟩ e).trans (pairs_read c n _)

theorem Prints.first_pair {c : Letter} (g : Prints w o (pairs c n))
    (pos : 0 < n) : Followed w o c := by
  intro i e
  exact g.zig_at (r := 0) (by omega) e

theorem Prints.last_pair {c : Letter} (g : Prints w o (pairs c n))
    (pos : 0 < n) : Preceded w (o+2*n) c.swap := by
  intro i e
  rw [g.zig_at (r := 2*n-1) (by omega) (by omega),zig,ite_eq_right (by omega)]

theorem Prints.alternates {c : Letter} (g : Prints w o (pairs c n))
    (lo : o ≤ i.val) (step : i.val+1 = j.val) (hi : j.val < o+2*n) :
    j ∈ alt i := by
  refine mem_alt.mpr ⟨.inl step,?_⟩
  rw [g.zig_at (r := i.val-o) (by omega) (by omega),
    g.zig_at (r := j.val-o) (by omega) (by omega)]
  unfold zig
  split <;> split <;> first | omega | cases c <;> decide

end FccHP
