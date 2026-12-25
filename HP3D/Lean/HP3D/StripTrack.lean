module

public import HP3D.StripMarks
public import HP3D.StripArcs

/-! Assemble a row in reverse order. Reserve every used H and every possible interior site. Only the meeting endpoint can be shared with the suffix. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour

structure Foot where
  start : ℕ
  used : ℕ
  held : ℕ
  clear : Bool

def base (j : ℕ) : Foot := ⟨j,bit j,bit j,true⟩

def attach (c : Arc) (f : Foot) : Foot :=
  ⟨c.x,c.piece ||| f.used,bit c.x ||| f.held,
    f.clear && (c.y == f.start) && (c.piece &&& f.used == 0)⟩

def draw (l : List Arc) (j : ℕ) := l.foldr attach (base j)

theorem draw_cons (c : Arc) (l : List Arc) (j : ℕ) :
    draw (c::l) j = attach c (draw l j) := rfl

theorem left_held (l : List Arc) (j : ℕ) :
    atSite (draw l j).start ∈ marks (draw l j).held := by
  cases l with
  | nil => exact (single_mark j).symm ▸ mem_singleton_self _
  | cons c l =>
    rw [draw_cons]
    simp [attach,join_marks,single_mark]

theorem left_used (l : List Arc) (j : ℕ) :
    point (draw l j).start ∈ zone (draw l j).used := by
  cases l with
  | nil => exact bit_self j
  | cons c l => exact includeL _ _ (includeL _ _ (bit_self c.x))

inductive Uses (D : Finset Site) : List Arc → Gaps → ℕ → Prop
  | nil : Uses D [] [] 0
  | cons {c : Arc} {l : List Arc} {a b : Gaps} {u v : ℕ}
      (h : c.Use D a u) (t : Uses D l b v) : Uses D (c::l) (a++b) (u+v)

variable {D : Finset Site} {l : List Arc} {w : Gaps} {u j : ℕ}

theorem assemble (use : Uses D l w u) (ok : ∀ c ∈ l, c.Sound)
    (h : (draw l j).clear = true) (g : marks (draw l j).held ⊆ D) :
    Built w (zone (draw l j).used) (point (draw l j).start) (point j)
      (125*l.length) (marks (draw l j).held) D u := by
  induction use with
  | nil =>
    have e : Wire (zone (bit j)) (point j) (point j) 0 0 :=
      ⟨_,Trace.zero (bit_self _),fun _ _ _ _ _ => by omega,steps_any _ 0⟩
    have f := keep (endpoints [] e) D
    change Built [] (zone (bit j)) (point j) (point j) 0 (marks (bit j)) D 0
    rw [single_mark]
    simpa [atSite] using f
  | @cons c l a b r t v _ ih =>
    rw [draw_cons] at h g ⊢
    simp only [attach,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨p,q⟩,d⟩ := h
    have y : atSite c.y ∈ marks (draw l j).held := q.symm ▸ left_held l j
    have m : point c.y ∈ zone (draw l j).used := q.symm ▸ left_used l j
    simp only [attach,join_marks,single_mark,singleton_union] at g ⊢
    rw [List.forall_mem_cons] at ok
    have part := ok.1.build v (show c.borders ⊆ D from by
      apply Subset.trans _ g
      exact insert_subset (by simp [atSite]) (singleton_subset_iff.mpr (mem_insert_of_mem y)))
    have rest := ih ok.2 p ((subset_insert ..).trans g)
    rw [← q] at rest
    have w := part.join rest (by
      rintro z (rfl|s) k
      · rfl
      exact (Set.disjoint_left.mp (clean d) s k).elim)
    rw [joined]
    apply w.mono _ (by simp [Nat.mul_add]; omega) _ (Subset.refl _) le_rfl
    · rintro z ((rfl|f)|f)
      · exact .inr m
      · exact .inl f
      exact .inr f
    exact insert_subset (mem_union_left _ (mem_insert_self ..)) subset_union_right

theorem from_arcs (use : Uses D l w u) (ok : l ⊆ arcs)
    (h : (draw l j).clear = true) (g : marks (draw l j).held ⊆ D) :
    Built w (zone (draw l j).used) (point (draw l j).start) (point j)
      (125*l.length) (marks (draw l j).held) D u :=
  assemble use (fun _ a => arc_sound (ok a)) h g

end Detour

end HP3D.Profile.Runs.Strip
