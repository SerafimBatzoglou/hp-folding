module

public import FccHP.ExpanderRename
public import FccHP.ExpanderPowers
public import FccHP.ExpanderExpansion

/-! Recursion on explicit numbered vertices. Square the old graph,
then zig-zag on the q^8 port labels. The degree returns to q^4. -/
@[expose] public section
namespace FccHP.Expander
variable {q n t : ℕ}

abbrev Seed (q : ℕ) := Equiv.Perm (Fin (q^8) × Fin (q*q))

def both (q : ℕ) : Fin (q^4) × Fin (q^4) ≃ Fin (q^8) :=
  finProdFinEquiv.trans (finCongr (by ring))

def pair (q : ℕ) : Fin (q*q) × Fin (q*q) ≃ Fin (q^4) :=
  finProdFinEquiv.trans (finCongr (by ring))

def grow (H : Seed q) (G : Equiv.Perm (Fin n × Fin (q^4))) :
    Equiv.Perm (Fin (n*q^8) × Fin (q^4)) :=
  rename finProdFinEquiv (pair q)
    (zig (rename (Equiv.refl _) (both q) (square G)) H)

theorem grow_contracts [NeZero q] {H : Seed q} {G : Equiv.Perm (Fin n × Fin (q^4))}
    (h : Contracts H (1/64)) (g : Contracts G (1/4)) :
    Contracts (grow H G) (1/4) :=
  rename_contracts _ _ (zig_contracts (rename_contracts _ _ (square_contracts g)) h)

def tower (H : Seed q) : Powers (q^8) (q^4)
  | 0 => Equiv.refl _
  | t+1 => rename (finCongr (pow_succ (q^8) t).symm) (Equiv.refl _) (grow H (tower H t))

theorem tower_contracts [NeZero q] {H : Seed q} (h : Contracts H (1/64)) (t : ℕ) :
    Contracts (tower H t) (1/4) := by
  induction t with
  | zero =>
    rw [tower]
    have one : Subsingleton (Fin ((q^8)^0)) := by rw [pow_zero]; infer_instance
    intro f m
    have a (i) : f i = 0 := by
      have eq : f = fun _ => f i := funext (fun j => congrArg _ (Subsingleton.elim j i))
      rw [eq,avg_const] at m
      exact m
    simp only [walk,energy,a,avg_const]
    norm_num
  | succ t ih =>
    rw [tower]
    exact rename_contracts _ _ (grow_contracts h ih)

theorem tower_cuts [NeZero q] {H : Seed q} (big : 8 ≤ q^4) (h : Contracts H (1/64)) (t : ℕ) :
    Cuts (tower H t) := expansion (tower_contracts h t) (by rwa [Fintype.card_fin])

end FccHP.Expander
