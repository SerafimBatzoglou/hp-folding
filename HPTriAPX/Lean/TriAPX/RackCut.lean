module
public import TriAPX.RackInterior

/-! The actual route at each cut of an ordinary or sliding rack. This
combines the L boundary, G filling and all short joins. -/
@[expose] public section
namespace TriAPX.Slots.Outer
variable {k i j : ℕ} {T : ℤ} (A : Outer k T) {z : Site}

def cut (i : ℕ) (a : 0 < i) (b : i < 8*k) : Route :=
  if g : i = 6*k then A.inset.path
  else if l : i = 7*k then A.S.boundary
  else A.rack.join i ⟨a,b,g,l⟩

theorem cutG (a : 0 < 6*k) (b : 6*k < 8*k) : A.cut (6*k) a b = A.inset.path := by
  simp [cut]

theorem cutL (a : 0 < 7*k) (b : 7*k < 8*k) : A.cut (7*k) a b = A.S.boundary := by
  simp [cut,show 7*k ≠ 6*k by omega]

theorem classify (a : 0 < i) (b : i < 8*k) :
    (i = 6*k ∧ A.cut i a b = A.inset.path) ∨
    (i = 7*k ∧ A.cut i a b = A.S.boundary) ∨
    ∃ h : Short k i, A.cut i a b = A.rack.join i h := by
  unfold cut
  split
  · exact .inl ⟨by assumption,rfl⟩
  split
  · exact .inr (.inl ⟨by assumption,rfl⟩)
  exact .inr (.inr ⟨⟨a,b,by assumption,by assumption⟩,rfl⟩)

theorem cut_ends (a : 0 < i) (b : i < 8*k) :
    (A.cut i a b).start = (A.rack.visit (i-1) (by omega)).finish ∧
    (A.cut i a b).finish = (A.rack.visit i b).start := by
  rw [(A.rack.ends b).1,(A.rack.ends (i := i-1) (by omega)).2]
  rcases A.classify a b with ⟨rfl,e⟩|⟨rfl,e⟩|⟨h,e⟩
  · rw [e]; exact A.inner_ends
  · rw [e]; exact A.endpoints
  rw [e]
  exact h.direction A.pitch_pos

theorem cut_visit (a : 0 < i) (b : i < 8*k) (t : j < 8*k)
    (x : (A.cut i a b).visits z) (y : (A.rack.visit j t).visits z) :
    (j+1 = i ∧ z = (A.cut i a b).start) ∨ (j = i ∧ z = (A.cut i a b).finish) := by
  rcases A.classify a b with ⟨rfl,e⟩|⟨rfl,e⟩|⟨h,e⟩ <;> rw [e] at x ⊢
  · exact (A.inner_touch t x y).imp_left fun g => ⟨by have := g.1; omega,g.2⟩
  · exact (A.touch t x y).imp_left fun g => ⟨by have := g.1; omega,g.2⟩
  exact A.rack.intersection h t x y

theorem cuts_disjoint (a : 0 < i) (b : i < 8*k) (u : 0 < j) (v : j < 8*k)
    (x : (A.cut i a b).visits z) (y : (A.cut j u v).visits z) : i = j := by
  rcases A.classify a b with ⟨rfl,e⟩|⟨rfl,e⟩|⟨h,e⟩ <;> rw [e] at x <;>
    rcases A.classify u v with ⟨rfl,q⟩|⟨rfl,q⟩|⟨g,q⟩ <;> rw [q] at y
  · exact (A.inset.separate x y).elim
  · exact (A.inner_avoid g x y).elim
  · exact (A.inset.separate y x).elim
  · exact (A.avoid g x y).elim
  · exact (A.inner_avoid h y x).elim
  · exact (A.avoid h y x).elim
  exact A.rack.different_joins h g x y

theorem cut_length (B : Outer k T) (same : A.rack = B.rack) (radius : A.S.R = B.S.R)
    (a : 0 < i) (b : i < 8*k) : (A.cut i a b).len = (B.cut i a b).len := by
  unfold cut
  split
  · rw [A.inner_length,B.inner_length,radius]
  split
  · rw [A.S.length,B.S.length,A.scale,B.scale,A.width,B.width,radius]
  rw [same]

end TriAPX.Slots.Outer
