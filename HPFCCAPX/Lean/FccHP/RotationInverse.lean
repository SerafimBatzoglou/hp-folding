module

public import FccHP.RotationQuery

/-! For reverse traversal, find the unique row whose two returned coordinates match. This uses the same rotation table. -/
@[expose] public section
namespace FccHP.Rotation
open Port (endpoint Fast)
open Expander (Seed Powers)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N D m n t i j q : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

def hit (p : Pair) (x d : ℕ) := flag (p.1 = x) * flag (p.2 = d)

def search (M : ℕ) (f : ℕ → ℕ → Pair) (n x d : ℕ) (g : ℕ → ℕ) :=
  ∑ i : Fin (n*M), hit (f (i.val / M) (i.val % M)) x d * g i.val

theorem search_eq (G : Map n D) (f : ℕ → ℕ → Pair)
    (h : ∀ p : Fin n × Fin D, f p.1.val p.2.val = nat (G p))
    (p : Fin n × Fin D) (g : ℕ → ℕ) :
    search D f n p.1.val p.2.val g = g (finProdFinEquiv (G.symm p)).val := by
  let t := finProdFinEquiv (G.symm p)
  have val (i : Fin (n*D)) :
      f (i.val/D) (i.val%D) = nat (G (finProdFinEquiv.symm i)) :=
    h (finProdFinEquiv.symm i)
  rw [search,Finset.sum_eq_single t]
  · rw [val]
    simp [t,hit,nat,flag]
  · intro i _ e
    rw [val]
    let u := G (finProdFinEquiv.symm i)
    have no : u ≠ p := by
      intro eq
      apply e
      rw [show t = finProdFinEquiv (G.symm p) from rfl,← eq]
      unfold u
      rw [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
    by_cases a : u.1 = p.1
    · have b : u.2 ≠ p.2 := fun h => no (Prod.ext a h)
      change hit (nat u) _ _ * _ = _
      simp [hit,nat,flag,Fin.val_inj,b]
    change hit (nat u) _ _ * _ = _
    simp [hit,nat,flag,Fin.val_inj,a]
  · simp

def reverse (M D : ℕ) (a : Data) (x d : ℕ) : Pair :=
  (search M (query D a) (get a 0) x d (· / M),search M (query D a) (get a 0) x d (· % M))

theorem reverse_eq (h : 1 < q^8) (H : Seed q) (p : Fin n × Fin (q^8*q^4)) :
    reverse (q^8*q^4) (q^4) (table n (Expander.tower H (Nat.clog (q^8) n))) p.1.val p.2.val =
      nat ((Expander.allSizes h (Expander.tower H) n).symm p) := by
  rw [reverse,(fields _ _).1,search_eq _ _ (query_eq h H) p,search_eq _ _ (query_eq h H) p]
  exact congrArg nat (finProdFinEquiv.symm_apply_apply _)

end FccHP.Rotation
