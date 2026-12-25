module

public import CubicHP.StackFlattenOrder

/-! Compute the actual local symbol from the parent, port, depths and widths. -/
@[expose] public section
namespace CubicHP.Machine.Stack.BinaryTower

open NPComplete.CookLevin
variable {U R : Type} {k : U → R} {x y z : U → Tape} {d : U → ℕ}

variable {i j : U → ℕ}

open Tower

def symbolBits (i j m w : ℕ) (v : Fin (2^j) → Bool) (q : Fin (2^(2^i))) : Tape :=
  let T := extChart i j
  groundBits i (point i q) ++ (List.ofFn fun t : Fin m =>
    groundBits i (T.evaluate (T.power (T.initial v) t.val) (point i q))).flatten ++
    List.replicate (w - 2^i*(m+1)) false

theorem symbol_order (i j m w : ℕ) (width : 2^i*(m+1) ≤ w)
    (v : Fin (2^j) → Bool) (q : Fin (2^(2^i))) :
    List.ofFn (symbol (extChart i j) (labeling i) width (v,q)) =
      symbolBits i j m w v q := by
  simp only [symbol,padOrder,flatOrder]
  rfl

theorem symbolFast {v : ∀ u, Fin (2^j u) → Bool} {q : ∀ u, Fin (2^(2^i u))}
    {m w : U → ℕ} (a : Count k x i) (b : Count k x j)
    (pw : Count k x (fun u => 2^i u)) (c : Count k x m) (s : Count k x w)
    (h : Fast k x (fun u => List.ofFn (v u))) (p : Count k x (fun u => (q u).val)) :
    Fast k x (fun u => symbolBits (i u) (j u) (m u) (w u) (v u) (q u)) := by
  have tab : Table k x (fun u => List.ofFn fun t : Fin (m u) =>
      let T := extChart (i u) (j u)
      groundBits (i u) (T.evaluate (T.power (T.initial (v u)) t.val) (point (i u) (q u)))) := by
    apply Table.ofFn c
    intro W f z t src idx
    exact valueFast (i := fun l => i (f l)) (j := fun l => j (f l))
      (v := fun l => v (f l)) (q := fun l => q (f l)) (src.trans (a.pull f))
      (src.trans (b.pull f)) (src.trans (pw.pull f)) (src.trans (h.pull f))
      (src.trans (p.pull f)) idx
  exact ((pointFast (i := i) (q := q) pw p).append tab.joined).append
    (blank (s.sub (pw.mul c.succ)))

theorem levelFast {t n m w : U → ℕ}
    (A : ∀ u, 2^i u = t u) (D : ∀ u, 2^j u = n u)
    (width : ∀ u, t u * (m u+1) ≤ w u)
    (v : ∀ u, Fin (n u) → Bool) (q : ∀ u, Fin (2^t u))
    (a : Count k x i) (b : Count k x j)
    (pw : Count k x t) (c : Count k x m) (s : Count k x w)
    (h : Fast k x (fun u => List.ofFn (v u))) (p : Count k x (fun u => (q u).val)) :
    Fast k x (fun u => List.ofFn (Tower.level _ _ (A u) (D u) (width u) (v u,q u))) := by
  have at' : (fun u => 2^i u) = t := funext A
  have dn : (fun u => 2^j u) = n := funext D
  subst t n
  apply (symbolFast (v := v) (q := q) a b pw c s h p).congr
  intro u
  exact (symbol_order _ _ _ _ (width u) (v u) (q u)).symm

end CubicHP.Machine.Stack.BinaryTower
