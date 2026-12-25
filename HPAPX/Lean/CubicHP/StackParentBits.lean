module

public import CubicHP.StackPortEncoding

/-! Load the parent as literal zero and one coefficients and evaluate any requested Frobenius power. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x y z : U → Tape} {d : U → ℕ}

variable {i j : U → ℕ}

open Tower

theorem atBit {n : U → ℕ} {v : ∀ u, Fin (n u) → Bool} {b : ∀ u, Fin (n u)}
    (t : Fast k x (fun u => List.ofFn (v u))) (p : Count k x (fun u => (b u).val)) :
    Fast k x (fun u => [v u (b u)]) := by
  apply ((t.discard p).inspect (fun o => o.getD false)).congr
  intro u
  simp [List.head?_drop]

theorem initialFast {v : ∀ u, Fin (2^j u) → Bool}
    (w : Count k x (fun u => 2^i u)) (h : Fast k x (fun u => List.ofFn (v u))) :
    Fast k x (fun u => extBits (i u) (j u) ((extChart (i u) (j u)).initial (v u))) := by
  have width : Count k x (fun u => 2^j u) := (Count.len h).congr fun u => List.length_ofFn
  have tab : Table k x (fun u => List.ofFn (fun a =>
      groundBits (i u) (if v u a then 1 else 0))) := by
    apply Table.ofFn width
    intro W f z a src idx
    have read := atBit (b := a) (src.trans (h.pull f)) idx
    obtain ⟨off,on'⟩ := constants (i := fun t => i (f t)) (src.trans (w.pull f))
    apply (read.guard on' off).congr
    intro t
    cases v (f t) (a t) <;> rfl
  apply tab.joined.congr
  intro u
  simp only [extBits,pack,Chart.initial,Equiv.apply_symm_apply]

theorem valueFast {v : ∀ u, Fin (2^j u) → Bool} {q : ∀ u, Fin (2^(2^i u))}
    {m : U → ℕ} (a : Count k x i) (b : Count k x j)
    (w : Count k x (fun u => 2^i u))
    (h : Fast k x (fun u => List.ofFn (v u))) (p : Count k x (fun u => (q u).val))
    (t : Count k x m) :
    Fast k x (fun u =>
      let T := extChart (i u) (j u)
      groundBits (i u) (T.evaluate (T.power (T.initial (v u)) (m u)) (point (i u) (q u)))) :=
  evaluateFast (v := fun u =>
    (extChart (i u) (j u)).power ((extChart (i u) (j u)).initial (v u)) (m u))
    (r := fun u => point (i u) (q u)) a b
    (powerFast (z := fun u => (extChart (i u) (j u)).initial (v u))
      a b t (initialFast w h)) (pointFast (q := q) w p)

end CubicHP.Machine.Stack.BinaryTower
