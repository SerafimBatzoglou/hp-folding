module

public import FccHP.Sight

/-! All surviving centers visible in one common chart obey the length
comparison in that chart. The center's own witness may use a different
origin and opposite normal. -/
@[expose] public section
namespace FccHP.Fold
open Rising
variable {w : Word} {f : Fold w} {x d v p q : Site} {l u : ℤ → ℤ}
  {N N' k M J : ℕ} {y z t j : ℤ} {i : Idx w}

theorem Clocked.observed (g : f.Clocked N k M J i) (space : Room N M J)
    (a : f.Bounded x d v p q N' k M l u) (s : Sight N' l u y z t j)
    (eq : f.pos i = middle x d v p l z j) :
    a.Correct y z t i ∧ (Unequal k M i → a.Both y z t i) := by
  obtain ⟨x',d',v',p',q',l',u',y',t',b,m,left,right,lo,hi,_,two,ok,_⟩ := g
  obtain ⟨r,h,e⟩ := centers_mem.mp m
  rw [Finset.mem_Icc] at h
  have row := space.rows
  have axial := space.axial
  have l1 := left.lt
  have l2 := right.lt
  have witness : Sight N l' u' y' 0 t' r :=
    ⟨left,right,by unfold Deep; omega,by unfold Deep; omega,by omega,by omega⟩
  have good := a.shared_clock b s witness (eq.symm.trans e) ok
  exact ⟨good,a.two_faces good two⟩

/-- A convenient sufficient margin. The observation chart is allowed to
be larger or smaller than the global witness. -/
theorem Bounded.sees (a : f.Bounded x d v p q N k M l u)
    (mz : Panel.Margin N (2*M+6) z) (mj : Panel.Margin N (2*M+1) j)
    (mark : Marker l u z) : ∃ y t, Sight N l u y z t j := by
  have m : Panel.Margin N (2*M+5) z := by unfold Panel.Margin at *; omega
  obtain ⟨y,h1,h2⟩ := a.nearby_prev m mark
  obtain ⟨t,g1,g2⟩ := a.nearby_next m mark
  have := h1.lt
  have := g1.lt
  unfold Panel.Margin at mz mj
  exact ⟨y,t,h1,g1,by unfold Deep; omega,by unfold Deep; omega,by omega,by omega⟩

def CommonClock (f : Fold w) (k M : ℕ) (i : Idx w) :=
  ∀ (x d v p q : Site) (N : ℕ) (l u : ℤ → ℤ) (y z t j : ℤ)
    (a : f.Bounded x d v p q N k M l u), Sight N l u y z t j →
      f.pos i = middle x d v p l z j →
      a.Correct y z t i ∧ (Unequal k M i → a.Both y z t i)

theorem common_length (f : Fold w) (R T k M : ℕ) (lower : 10000 ≤ 2*k) (upper : 2*k ≤ M)
    (large : 10^8*M ≤ R) (align : 100*R ≤ T) :
    ∃ E F : Finset (Idx w),
      E.card * (T+1) ≤
        (f.deficit + (pieceSeeds w k M).card) * (2*R+200*T+211)^3 * (T+1) +
        288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 ∧
      F.card * (2*(R/1000)+1) ≤ (hs w).card * 12 * tipCost M ∧
      ∀ i : Idx w, Center i → i ∉ E ∪ F →
        f.Clocked (R/4) k M (R/1000) i ∧ f.CommonClock k M i := by
  obtain ⟨E,F,l1,l2,g⟩ := f.length_theorem R T k M lower upper large align
  change 100000000*M ≤ R at large
  have room : Room (R/4) M (R/1000) := ⟨by omega,by omega,by omega⟩
  refine ⟨E,F,l1,l2,?_⟩
  intro i h out
  have r := g i h out
  exact ⟨r,fun _ _ _ _ _ _ _ _ _ _ _ _ a s => r.observed room a s⟩

end FccHP.Fold
