module

public import FccHP.TorusColors
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Enumerate the 315 up faces once. Each contributes one internal
edge per color pair. Add two shared edges per element and pair. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}

abbrev Key (n m : ℕ) := (Fin m × Fin 315) ⊕ (Side × Fin n × Bool)
def count (n m : ℕ) := 315*m+6*n
def labels (n m : ℕ) := 324*(m+n)

def number (n m : ℕ) : Key n m ≃ Fin (count n m) :=
  let b : Fin n × Bool ≃ Fin (n*2) :=
    ((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let r : Side × Fin n × Bool ≃ Fin (3*(n*2)) :=
    ((Equiv.refl _).prodCongr b).trans finProdFinEquiv
  ((finProdFinEquiv.sumCongr r).trans finSumFinEquiv).trans (finCongr (by unfold count; omega))

def vid (n m : ℕ) : Node n m ≃ Fin (labels n m) :=
  (finProdFinEquiv.prodCongr finSumFinEquiv).trans finProdFinEquiv

def grid : Fin (18*18) ≃ Point := finProdFinEquiv.symm

def anchors := (List.ofFn grid).filter (fun q => decide (up q))

theorem anchors_mem : p ∈ anchors ↔ up p := by
  rw [anchors,List.mem_filter,List.mem_ofFn,decide_eq_true_eq]
  exact and_iff_right (grid.surjective p)

theorem anchors_nodup : anchors.Nodup :=
  (List.nodup_ofFn_ofInjective grid.injective).filter _

theorem anchors_size : anchors.length = 315 := by
  have e : anchors.toFinset = ups := by ext x; simp [anchors_mem,ups]
  rw [← List.toFinset_card_of_nodup anchors_nodup,e,up_count]

def anchor (k : Fin 315) : Point := anchors.get (finCongr anchors_size.symm k)

theorem anchor_up (k : Fin 315) : up (anchor k) := anchors_mem.mp (List.get_mem _ _)

theorem anchor_inj : Function.Injective anchor :=
  fun _ _ h => (finCongr anchors_size.symm).injective (anchors_nodup.get_inj_iff.mp h)

theorem anchor_exists (h : up p) : ∃ k, anchor k = p := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (anchors_mem.mpr h)
  obtain ⟨k,rfl⟩ := (finCongr anchors_size.symm).surjective i
  exact ⟨k,rfl⟩

end FccHP.Torus
