module

public import SquareHP.Four

/-! Index the four actual local cells by slot and half. These labels
    impose no requirement on their geometric orientation. -/
@[expose] public section
namespace SquareHP.Rails.Size.Plan

def activeNo (j : ℕ) (a : Signs) := (if a.1 then 33 else 31) + 33*j
def activeRow (a : Signs) : Fin 5 := if a.2 then 3 else 1
def activeBase (a : Signs) : ℕ := if a.2 then 2 else 0

theorem activePos (j : ℕ) (a : Signs) : AtActivation j (activeNo j a) := by
  unfold activeNo AtActivation
  split <;> simp

theorem activeOff (a : Signs) : activeBase a ≤ 2 := by
  unfold activeBase
  split <;> decide

theorem activeChoice (a : Signs) :
    (activeBase a = 0 ∧ activeRow a = 1) ∨ (activeBase a = 2 ∧ activeRow a = 3) := by
  unfold activeBase activeRow
  split <;> decide

theorem activeRecover {j k : ℕ} {a b : Signs}
    (eq : activeNo j a = activeNo k b) (side : a.2 = b.2) : j = k ∧ a = b := by
  unfold activeNo at eq
  have : j = k := by split_ifs at eq <;> omega
  refine ⟨this,Prod.ext ?_ side⟩
  split_ifs at eq <;> first | omega | simp_all

variable (P : Plan) (f : Fold P.word) (low : 672*(P.size.ceiling-f.score) < P.size.mobile)
  {l : ℕ} (h : Program.Block l)

structure Cluster (j : ℕ) : Prop where
  valid : j < P.size.countF l
  kept : (P.program.grid f low h).Kept P.size.baseLink (P.size.pitch l) j

theorem rail_clusters (rail : l ≠ 10) (j : ℕ) (hj : j < 4) : P.Cluster f low h j := by
  refine ⟨by rwa [countF,ite_eq_right rail],?_⟩
  rw [pitch,ite_eq_right rail]
  exact P.all_rails f low h rail j hj

theorem mobile_clusters (g : Program.Block 10) :
    ∃ D : Finset ℕ, D.card*3 ≤ 400*(P.size.ceiling-f.score) ∧
      ∀ j, j < P.size.groups → j ∉ D → P.Cluster f low g j := by
  obtain ⟨D,b,t⟩ := P.mobile_groups f low g
  exact ⟨D,b,fun j hj ok => ⟨hj,t j hj ok⟩⟩

noncomputable def ordinal (j : ℕ) (a : Signs) :=
  (P.program.grid f low h (activeRow a)).holder (P.place l (activeNo j a))

namespace Cluster
variable {P f low h} {j : ℕ} (C : P.Cluster f low h j)

include C in
theorem trigger (a : Signs) :
    P.Trigger f low h j (P.ordinal f low h j a) (activeNo j a) (activeRow a) := by
  obtain ⟨u,v⟩ := P.size.activation_inside h C.valid (activePos j a)
  exact ⟨C.valid,activePos j a,C.kept,P.program.grid_find f low h _ u v⟩

noncomputable def cell (a : Signs) : P.program.Cell f :=
  P.program.localCell f low h (C.trigger a).held.1 (activeOff a)

noncomputable def region : Set Site := ⋃ a, (C.cell a).region

theorem wall {x y : P.program.Entry f} (U : P.program.Brackets f x y) :
    Disjoint (U.wall low).region C.region := by
  apply Set.disjoint_left.mpr
  intro p u v
  obtain ⟨a,m⟩ := Set.mem_iUnion.mp v
  exact Set.disjoint_left.mp (U.wall_local low h (C.trigger a).held.1 (activeOff a)) u m

theorem strip {x y : P.program.Entry f} (U : P.program.Brackets f x y) (mobile : l = 10) :
    C.region ⊆ (U.trap low).region := by
  intro p v
  obtain ⟨a,m⟩ := Set.mem_iUnion.mp v
  exact (C.trigger a).in_strip U mobile (activeOff a) m

end Cluster
end SquareHP.Rails.Size.Plan
