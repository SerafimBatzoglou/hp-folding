module

public import FccHP.Prune

/-! A tripartite graph given by the three edge arrays. Vertex
names are interpreted within their own part. Edge IDs are local
to AB, BC or AC. Simple instances have no duplicate rows. -/
@[expose] public section
namespace FccHP
open Seven
variable {g p bits : ℕ} {V : Type}

structure Tripartite (V : Type) (g : ℕ) where
  ab : Fin g → V × V
  bc : Fin g → V × V
  ac : Fin g → V × V

abbrev Selection (g : ℕ) := Fin g → Option (Fin g × Fin g)

def Selection.size (c : Selection g) : ℕ :=
  (Finset.univ.filter (fun i => (c i).isSome)).card

theorem Selection.bound (c : Selection g) : c.size ≤ g := by
  simpa [size] using (Finset.card_filter_le (Finset.univ : Finset (Fin g)) (fun i => (c i).isSome))

namespace Tripartite

def Simple (G : Tripartite V g) :=
  Function.Injective G.ab ∧ Function.Injective G.bc ∧ Function.Injective G.ac

def Forms (G : Tripartite V g) (i l r : Fin g) :=
  (G.ac i).1 = (G.ab l).1 ∧ (G.ab l).2 = (G.bc r).1 ∧ (G.ac i).2 = (G.bc r).2

instance [DecidableEq V] (G : Tripartite V g) (i l r : Fin g) :
    Decidable (G.Forms i l r) := by unfold Forms; infer_instance

structure Packing (G : Tripartite V g) (c : Selection g) : Prop where
  forms : ∀ i l r, c i = some (l,r) → G.Forms i l r
  separate : ∀ i j, i ≠ j → ∀ l r l' r', c i = some (l,r) → c j = some (l',r') →
    l ≠ l' ∧ r ≠ r'

/-- Use the two disjoint ranges in the outside group. -/
def abKey (x : Inner g p) : Side g p := (⟨x.1.val,by omega⟩,x.2)
def bcKey (x : Inner g p) : Side g p := (⟨g+x.1.val,by omega⟩,x.2)

theorem abKey_iff (x y : Inner g p) : abKey x = abKey y ↔ x = y := by
  simp only [abKey,Prod.ext_iff,Fin.ext_iff]

theorem bcKey_iff (x y : Inner g p) : bcKey x = bcKey y ↔ x = y := by
  simp only [bcKey,Prod.ext_iff,Fin.ext_iff,Nat.add_right_inj]

end Tripartite
end FccHP
