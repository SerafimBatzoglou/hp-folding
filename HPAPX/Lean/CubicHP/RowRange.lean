module

public import CubicHP.RowOffsets

/-! Convert the local bounds on expanded gate counts to margins on
    actual positions in any unit walk, uniformly over a full packet. -/
@[expose] public section
namespace CubicHP
open Spell
variable {g m B o n i j : ℕ} {ss : List Strand} {s : Strand}
  {gs : List Gate} {ds : List ℕ}

theorem baseOf_le (h : ∀ q ∈ ds, q ≤ 4) (o i j : ℕ) :
    baseOf o ds i ≤ baseOf o ds j + 26 * (i-j) := by
  have one (k : ℕ) : baseOf o ds k ≤ baseOf o ds (k+1) ∧
      baseOf o ds (k+1) ≤ baseOf o ds k + 26 := by
    unfold baseOf
    by_cases lt : k < ds.length
    · have := h _ (List.getElem_mem lt)
      rw [List.take_add_one,List.getElem?_eq_getElem lt,Option.toList_some,span_append,show span [ds[k]] = 6+5*ds[k]+0 by rfl]
      omega
    · rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega)]
      omega
  by_cases le : i ≤ j
  · exact (monotone_nat_of_le_succ (f := baseOf o ds) (fun k => (one k).1) le).trans
      (Nat.le_add_right ..)
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge le)
    clear le
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      have := (one (j+d)).2
      omega

theorem Spell.Occurs.near {u v : Idx (word g m ss)} {r : ℕ}
    (a : Occurs u n s i) (b : Occurs v n s j) (f : Fold (word g m ss))
    (range : ∀ q ∈ s.gates, q ≤ 4) (lo : i ≤ j+r) (hi : j ≤ i+r) :
    f.pos v ∈ box (26*r) (f.pos u) := by
  have := baseOf_le range (origin g m ss n s) i j
  have := baseOf_le range (origin g m ss n s) j i
  apply f.distance <;> rw [a.coord,b.coord] <;> omega

namespace Row
variable (z : Row B gs ds)

theorem back_bound (o : ℕ) :
    z.lead o ≤ baseOf o ds z.back ∧
    baseOf o ds z.back ≤ z.lead o + 3*span z.s.l + 22 := by
  have h := congrArg span z.cut
  rw [span_append] at h
  rw [z.back_eq]
  omega

theorem margin {f : Fold (word g m ss)} {u : Idx (word g m ss)}
    (hit : u.val = baseOf o ds z.back + 2)
    (c : f.Ready (100*B+200) (f.pos u)) :
    Margin f B (z.lead o) (z.lead o + 3*span z.s.l + 22) := by
  have := z.back_bound o
  have := z.s.plain.bound
  have := z.s.short
  intro i lo hi
  exact c.index (by omega) (by omega)

theorem first_visit : Visit B ds z.first z.s.u z.s.l z.s.v := by
  have := z.le
  refine ⟨z.s.full,z.s.plain,z.s.short,z.s.even,z.s.start,z.s.stop,?_,?_⟩
  · unfold first; omega
  · rw [passes_length]; unfold first; omega

theorem third_visit : Visit B ds z.third z.s.u z.s.l z.s.v := by
  have := z.le
  refine ⟨z.s.full,z.s.plain,z.s.short,z.s.even,z.s.start,z.s.stop,?_,?_⟩
  · unfold third; omega
  · rw [passes_length]; unfold third; omega

theorem outer_even : span (ds.take z.first) % 2 = 0 ∧ span (ds.take z.third) % 2 = 0 := by
  have a := z.first_visit.parity
  have b := z.third_visit.parity
  have u : z.first ≤ z.s.u.length + z.s.l.length := Nat.add_le_add_left z.le _
  have v : z.s.u.length + 2*z.s.l.length + 1 < z.third := by unfold third; omega
  omega

end Row
end CubicHP
