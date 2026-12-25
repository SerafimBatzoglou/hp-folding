module

public import CubicHP.Reserve

/-! Three arbitrary unused core programs run straight. Their
    lengths may differ, and the three idle rails remain in the tile. -/
@[expose] public section
namespace CubicHP.Build
open Spell
variable {g M w : ℕ}

def select (A D S : Strand) (k : Fin 3) :=
  if k = 0 then A else if k = 1 then D else S

def extra (e : Fin g) (A D S : Strand) :=
  (List.finRange 3).flatMap fun k => [linePart (select A D S k) (beyond e k)]

theorem extra_sources (e : Fin g) (A D S : Strand) :
    (extra e A D S).map Placed.source = [A,D,S] := rfl

theorem park_extra {m : ℕ} (e : Fin g) (A D S : Strand)
    (ok : ∀ t ∈ [A,D,S], Rated m t ∧ t.white = false ∧ span t.gates % 2 = 0) :
    Parked g m (outside e) (extra e A D S) := by
  have h (k : Fin 3) : select A D S k ∈ [A,D,S] := by
    unfold select
    split_ifs <;> simp
  have step (k : Fin 3) (_ : k ∈ List.finRange 3) :
      Parked g m {beyond e k} [linePart (select A D S k) (beyond e k)] := by
    obtain ⟨rat,c,ev⟩ := ok _ (h k)
    exact park_bar rat (by rw [c]; exact beyond_color e k) (beyond_bound e k) ev
  have sep (i : Fin 3) (_ : i ∈ List.finRange 3) (j : Fin 3) (_ : j ∈ List.finRange 3)
      (ne : i ≠ j) : Disjoint ({beyond e i} : Set Rail) {beyond e j} := by
    have diff : beyond e i ≠ beyond e j := fun eq => ne (beyond_unique eq).2
    simpa using diff
  apply (park_many _ _ _ step sep (List.nodup_finRange 3)).mono
  rintro a ⟨k,_,hk⟩
  exact ⟨k,(show a = beyond e k from hk).symm⟩

theorem park_unmatched (e : Fin g) (A D S : Strand)
    (ok : ∀ t ∈ [A,D,S], Rated (K w*M) t ∧ t.white = false ∧ span t.gates % 2 = 0) :
    Parked g (K w*M) (region e) (extra e A D S ++ idleGroup M w e) := by
  have sub : {a | a ∈ spares (base e)} ⊆ {a | a ∈ tile (base e)} := by
    intro a ha
    exact (tile_split _).symm ▸ List.mem_append_right _ ha
  have own := (park_idle M w e).mono sub
  exact ((park_extra e A D S ok).append own (far e e).symm).mono
    (fun _ h => Or.symm h)

end CubicHP.Build
