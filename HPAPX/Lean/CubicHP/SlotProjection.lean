module

public import CubicHP.PortDegree

/-! Project a permutation graph on N vertices onto n vertices with
    d slots per vertex. The unused slots carry the identity map. -/
@[expose] public section
namespace CubicHP.Mix

open Expansion
variable {n d N : ℕ}

def slots : (Fin (d*n) × Fin d) ≃ Port n (d*d) :=
  ((Equiv.prodCongr (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))
    (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)).trans
      (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)

variable (up : N ≤ d*n)
def reduce (j : Fin N) : Fin n :=
  (finProdFinEquiv.symm (Fin.castLE up j)).2

def port (p : Fin N × Fin d) : Port n (d*d) :=
  slots (Fin.castLE up p.1,p.2)

theorem port_inj : Function.Injective (port up) := by
  intro p q eq
  have t := slots.injective eq
  have b := congrArg Prod.snd t
  exact Prod.ext (Fin.castLE_injective up (congrArg Prod.fst t)) b

theorem slot_first (p : Fin N × Fin d) : (port up p).1 = reduce up p.1 := rfl

theorem section_reduce (lo : n ≤ N) (i : Fin n) : reduce up (Fin.castLE lo i) = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

def padded {L : ℕ} (h : N ≤ L) (e : Equiv.Perm (Fin N)) (x : Fin L) : Fin L :=
  if ok : x.val < N then Fin.castLE h (e ⟨x.val,ok⟩) else x

theorem padded_inj {L : ℕ} (h : N ≤ L) (e : Equiv.Perm (Fin N)) :
    Function.Injective (padded h e) := by
  intro x y eq
  unfold padded at eq
  split at eq <;> split at eq
  · have vals := congrArg Fin.val (e.injective (Fin.castLE_injective h eq))
    exact Fin.ext vals
  · subst y
    simp_all
  · subst x
    simp_all
  · exact eq

variable (G : Moves (Fin N) (Fin d))
def redirect (p : Port n (d*d)) : Port n (d*d) :=
  let x := slots.symm p
  slots (padded up (G x.2) x.1,x.2)

theorem redirect_inj : Function.Injective (redirect up G) := by
  have h : Function.Injective (fun p : Fin (d*n) × Fin d => (padded up (G p.2) p.1,p.2)) := by
    rintro ⟨x,i⟩ ⟨y,j⟩ eq
    have ij : i = j := congrArg Prod.snd eq
    subst j
    exact Prod.ext (padded_inj up (G i) (congrArg Prod.fst eq)) rfl
  exact slots.injective.comp (h.comp slots.symm.injective)

theorem redirects (p : Fin N × Fin d) :
    redirect up G (port up p) = port up (G p.2 p.1,p.2) := by
  simp [redirect,port,padded]

end CubicHP.Mix
