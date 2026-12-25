module

public import SquareFold.TracePiece

/-! The opposite slots may straddle their original seam.
They lie inside two concatenated copies of a climbing row. -/
@[expose] public section
namespace SquareFold.Alignment

abbrev Column := Slot ℤ ℤ

def Window (B : List Column) := ∃ U V, Climb (U++(B++V))

variable {A B : List Column}

theorem Window.prefix (h : Window (A++B)) : Window A := by
  obtain ⟨U,V,q⟩ := h
  exact ⟨U,B++V,by rwa [List.append_assoc A] at q⟩

theorem Window.suffix (h : Window (A++B)) : Window B := by
  obtain ⟨U,V,q⟩ := h
  exact ⟨U++A,V,by rwa [List.append_assoc A,← List.append_assoc U] at q⟩

theorem Window.tail {a : Column} (h : Window (a::B)) : Window B :=
  Window.suffix (A := [a]) h

theorem window_row {L : List Token} (r : List.IsRotated (row L) B) : Window B := by
  obtain ⟨U,V,e,t⟩ := rotation_cut r
  have h := doubled L
  rw [e] at h
  exact ⟨U,V,by simpa only [t,List.append_assoc] using h⟩

theorem Window.initial (h : Window B) (u : Bool) {i j : ℕ}
    (l : i ≤ j) (a : i < B.length) (b : j < B.length)
    (q : supplies u (j+1) B[j].rank) : supplies u (i+1) B[i].rank := by
  obtain ⟨U,V,g⟩ := h
  have eq (k : ℕ) (m : k < B.length) :
      (U++(B++V))[U.length+k]'(by simp; omega) = B[k] := by
    rw [List.getElem_append_right (by omega : U.length ≤ U.length+k)]
    simp only [Nat.add_sub_cancel_left,List.getElem_append_left m]
  rw [← eq i a]
  apply g.initial u l
  rwa [eq j b]

theorem Window.breakpoint (h : Window B) (u : Bool) :
    ∃ k ≤ B.length, ∀ i (a : i < B.length), supplies u (i+1) B[i].rank ↔ i < k := by
  classical
  let stop := fun i => ∀ a : i < B.length, ¬ supplies u (i+1) B[i].rank
  have endp : stop B.length := by simp [stop]
  have e : ∃ i, stop i := ⟨_,endp⟩
  refine ⟨Nat.find e,Nat.find_min' e endp,fun i a => ⟨?_,?_⟩⟩
  · intro p
    by_contra! f
    have b := lt_of_le_of_lt f a
    exact (Nat.find_spec e) b (h.initial u f b a p)
  intro l
  by_contra z
  exact Nat.find_min e l (fun _ => z)

end SquareFold.Alignment
