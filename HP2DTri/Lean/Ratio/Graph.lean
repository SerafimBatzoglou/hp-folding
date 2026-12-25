module
public import Ratio.Gaps

/-! Weighted paths, including acceptance after the final H. -/
@[expose] public section
namespace Ratio

structure Graph (ι : Type) where
  start : ι
  last : ι → Prop
  edge : ι → Flag → ι → ℕ → Prop

namespace Graph
variable {ι : Type} (G : Graph ι)

inductive Path : ι → Flags → ι → ℕ → Prop
  | nil (i : ι) : Path i [] i 0
  | cons {i j m : ι} {k : Flag} {w : Flags} {v s : ℕ} :
      G.edge i k j v → Path j w m s → Path i (k::w) m (v+s)

def Accept (i : ι) (w : Flags) (s : ℕ) := ∃ j, G.Path i w j s ∧ G.last j

variable {G} {i j m : ι} {w t : Flags} {s r : ℕ}

theorem Path.append (a : G.Path i w j s) (b : G.Path j t m r) :
    G.Path i (w ++ t) m (s+r) := by
  induction a with
  | nil => simpa
  | cons e _ ih =>
    rw [List.cons_append, Nat.add_assoc]
    exact .cons e (ih b)

theorem Accept.cons {v : ℕ} {k : Flag} (a : G.edge i k j v) (b : G.Accept j w s) :
    G.Accept i (k::w) (v+s) := by
  obtain ⟨m,path,done⟩ := b
  exact ⟨m,.cons a path,done⟩

theorem Path.finish (a : G.Path i w j s) (b : G.Accept j t r) :
    G.Accept i (w ++ t) (s+r) := by
  obtain ⟨m,path,done⟩ := b
  exact ⟨m,a.append path,done⟩

/-- Class paths may choose the best physical edge for their destination.
Only existence of a representative move is needed for every offer. -/
structure Lift {σ : Type} (F : Graph σ) (G : Graph ι) where
  cls : σ → ι
  start : cls F.start = G.start
  last : ∀ x, G.last (cls x) → F.last x
  step : ∀ x k j v, G.edge (cls x) k j v → ∃ y, cls y = j ∧ F.edge x k y v

theorem Lift.path {σ : Type} {F : Graph σ} (L : Lift F G)
    (p : G.Path i w j s) (x : σ) (hx : L.cls x = i) :
    ∃ y, L.cls y = j ∧ F.Path x w y s := by
  induction p generalizing x with
  | nil => exact ⟨x,hx,.nil _⟩
  | cons e _ ih =>
    obtain ⟨y,hy,step⟩ := L.step x _ _ _ (hx.symm ▸ e)
    obtain ⟨z,hz,q⟩ := ih y hy
    exact ⟨z,hz,.cons step q⟩

theorem Lift.accept {σ : Type} {F : Graph σ} (L : Lift F G)
    (p : G.Accept G.start w s) : F.Accept F.start w s := by
  obtain ⟨j,q,h⟩ := p
  obtain ⟨y,hy,path⟩ := L.path q _ L.start
  exact ⟨y,path,L.last _ (hy.symm ▸ h)⟩

end Graph
end Ratio
