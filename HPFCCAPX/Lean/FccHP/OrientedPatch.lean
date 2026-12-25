module

public import FccHP.Launch

/-! The normalized marker profile outside a single quantitative
exceptional set, prior to accounting for excess piece length. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {N k R T : ℕ} {S : Finset (Idx w)}

theorem center_rising {i : Idx w} (a : Center i) (lo : 15390 ≤ R)
    (le : 6*(2*R+1) ≤ T) (room : 3*N+4 ≤ R) (length : 400 ≤ k) (wide : 21*k < N)
    (seeds : faceSeeds w k ⊆ S) (out : i ∉ f.discarded S R T) :
    ∃ d v p q l u, f.Rising (f.pos i) d v p q N k l u := by
  have miss : f.pos i ∉ f.stripZone (S.image f.pos) R T :=
    fun h => out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  obtain ⟨d,v,p,q,l,u,_,g⟩ := center_strip a lo le room (by omega) wide
    ((row_subset_face w k).trans seeds) miss
  have clean := (stripZone_clean miss).2
  have tied : f.AttachedBox (f.pos i) N := by
    intro j h
    exact attached_of_out (k := k) (fun r => clean _ (box_mono h (by omega))
      (Finset.mem_image.mpr ⟨j,seeds r,rfl⟩))
  have u' : f.Oriented (f.pos i) d v p q N k l u := ⟨g,length,tied⟩
  rcases u'.normalize with b|b
  · exact ⟨_,_,_,_,_,_,b⟩
  · exact ⟨_,_,_,_,_,_,b⟩

/-- The two physical profiles are determined by the same indicator
function. Every marker also has the four mandatory families of
departures given by Rising.launches. -/
theorem oriented_patch (f : Fold w) (R T N k : ℕ)
    (lo : 15390 ≤ R) (le : 6*(2*R+1) ≤ T) (room : 3*N+4 ≤ R)
    (length : 400 ≤ k) (wide : 21*k < N) :
    ∃ E : Finset (Idx w),
      E.card * (T+1) ≤
        (f.deficit + (faceSeeds w k).card) * (2*R+200*T+211)^3 * (T+1) +
        288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 ∧
      ∀ i : Idx w, Center i → i ∉ E →
        ∃ d v p q l u, f.Rising (f.pos i) d v p q N k l u ∧ Marker l u 0 ∧
          (∀ z, Deep N z → u (z+1) = u z - flag l u z ∧ l (z+1) = l z - flag l u (z+1)) ∧
          ∀ z t, InRows N z → InRows N t → Marker l u z → Marker l u t →
            z < t → (k : ℤ) < 200*(t-z) := by
  refine ⟨f.discarded (faceSeeds w k) R T,f.discard_bound _ _ _,?_⟩
  intro i a h
  obtain ⟨d,v,p,q,l,u,b⟩ := center_rising a lo le room length wide (Finset.Subset.refl _) h
  exact ⟨d,v,p,q,l,u,b,b.toStrip.origin_marker,fun _ => b.pattern,
    fun _ _ => b.toStrip.spacing⟩

end FccHP.Fold
