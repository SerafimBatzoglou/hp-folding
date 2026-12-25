module

public import CubicHP.CombinePark

/-! Place a finite list of independent groups and collect all
    their cores. A single straight bar provides the base case. -/
@[expose] public section
namespace CubicHP.Build
open Spell
variable {g m : ℕ}

theorem park_many {α : Type} (p : List α) (S : α → Set Rail) (group : α → List Placed)
    (ok : ∀ i ∈ p, Parked g m (S i) (group i))
    (dis : ∀ i ∈ p, ∀ j ∈ p, i ≠ j → Disjoint (S i) (S j)) (nd : p.Nodup) :
    Parked g m {a | ∃ i ∈ p, a ∈ S i} (p.flatMap group) := by
  induction p with
  | nil => exact park_empty
  | cons i l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have next := ih (fun j hj => ok _ (List.mem_cons_of_mem _ hj))
      (fun j hj k hk => dis _ (List.mem_cons_of_mem _ hj) _ (List.mem_cons_of_mem _ hk)) tail
    have sep : Disjoint (S i) {a | ∃ j ∈ l, a ∈ S j} := by
      apply Set.disjoint_left.mpr
      rintro a ha ⟨j,m,u⟩
      have ne : i ≠ j := fun e => fresh (e ▸ m)
      exact Set.disjoint_left.mp (dis i (by simp) j (List.mem_cons_of_mem _ m) ne) ha u
    rw [List.flatMap_cons]
    refine ((ok i (by simp)).append next sep).mono ?_
    rintro a (m|⟨j,hj,u⟩)
    · exact ⟨i,by simp,m⟩
    · exact ⟨j,List.mem_cons_of_mem _ hj,u⟩

def linePart (t : Strand) (a : Rail) : Placed :=
  ⟨t,bar 0 a (core t.gates),a,a,finish 0 t.gates⟩

theorem park_bar {a : Rail} {t : Strand} (rat : Rated m t) (col : Color a t.white)
    (bd : Bound g a) (ev : span t.gates % 2 = 0) :
    Parked g m {a} [linePart t a] := by
  have len := rat.bounds.2.2
  have legal : (linePart t a).Legal g m {a} := by
    refine ⟨bar_core _ _ _,rfl,rfl,?_,?_,?_,col,col,bd,bd⟩ <;>
      simp only [linePart,finish] <;> omega
  constructor
  · simpa only [List.mem_singleton,forall_eq] using legal
  · simpa [contents,linePart,Single] using bar_unique 0 a (core t.gates)
  · simp
  · simp
  · rintro ⟨l,y,b⟩ h
    simp only [contents,List.flatMap_cons,List.flatMap_nil,List.append_nil,linePart] at h
    obtain ⟨rfl,lo,hi⟩ := bar_member h
    rw [core_length] at hi
    exact ⟨rfl,by dsimp; omega,by dsimp; omega⟩
  · intro s hs
    obtain rfl := List.mem_singleton.mp hs
    rintro ⟨l,y,b⟩ h
    simp only [contents,List.flatMap_cons,List.flatMap_nil,List.append_nil,linePart] at h
    obtain ⟨_,lo,hi⟩ := bar_member h
    rw [core_length] at hi
    exact ⟨fun _ => lo,fun _ => by simp only [linePart,finish]; omega⟩

end CubicHP.Build
