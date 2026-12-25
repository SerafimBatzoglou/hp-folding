module

public import CubicHP.Ports

/-! One block of outgoing ports per occurrence. Both endpoints are
    drawn from the same variable's sorted occurrence list. -/
@[expose] public section
namespace CubicHP.Expansion
open Clause
variable {d D H : ℕ} (G : Steps d) {l m : ℕ} (F : Formula l m)

def serial : Occ l × Fin d ≃ Fin ((l*3)*d) :=
  (Equiv.prodCongr Edges.index (Equiv.refl _)).trans finProdFinEquiv

def embed (v : Fin m) (p : Port (fiber F v).card d) : Fin ((l*3)*d) :=
  serial (point F v p.1,p.2)

theorem embed_inj (v : Fin m) : Function.Injective (embed (d := d) F v) := by
  intro p q eq
  have h := serial.injective eq
  have ht := congrArg Prod.snd h
  exact Prod.ext (distinct F v (congrArg Prod.fst h)) ht

def target (x : Occ l) (a : Fin d) : Occ l :=
  let v := F.var x
  let i := (numbering F v).symm ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  point F v (G _ (i,a))

theorem target_at (v : Fin m) (i : Fin (fiber F v).card) (a : Fin d) :
    target G F (point F v i) a = point F v (G _ (i,a)) := by
  suffices h : ∀ (w : Fin m) (e : F.var (point F v i) = w),
      point F w (G _ ((numbering F w).symm
        ⟨point F v i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩,a)) =
        point F v (G _ (i,a)) from h _ rfl
  intro w e
  have eq : v = w := (owner F v i).symm.trans e
  cases eq
  simp [point]

def globalEdges : Edges F ((l*3)*d) where
  src j := (serial.symm j).1
  dst j := target G F (serial.symm j).1 (serial.symm j).2
  same _ := (owner F _ _).symm

theorem endpoints (v : Fin m) (p : Port (fiber F v).card d) :
    (globalEdges G F).src (embed F v p) = point F v p.1 ∧
    (globalEdges G F).dst (embed F v p) = point F v (G _ p) := by
  simp [globalEdges,embed,target_at]

end CubicHP.Expansion
