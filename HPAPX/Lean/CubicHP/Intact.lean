module

public import CubicHP.FaceChoice

/-! An intact gadget has exactly one incident face selected at
    every internal edge. Connectivity makes the V choices constant. -/
@[expose] public section
namespace CubicHP.Patch
variable {p n : ℕ} (S : System p n)

abbrev Pack (p n : ℕ) := Finset (EdgeTriple (count p n 27))
def Intact (P : Pack p n) (t : Fin p) :=
  ∀ c, ∀ i : Fin 33, i.val < 27 → edge S t i ∈ P.image (ref c)
def selected (P : Pack p n) :=
  Finset.univ.filter (fun t => ∀ i, V S t i ∈ P)

variable {S} {C : Covered S} {P : Pack p n} {t : Fin p}
theorem forced (h : (graph C).Packing P) (ok : Intact S P t) (c : Cut)
    (i : Fin 33) (hi : i.val < 27) :
    V S t (back c i) ∈ P ↔ U S t i ∉ P := by
  constructor
  · intro a b
    exact separate S t i _ (unique h c b a (by rw [refU,refV,fb]))
  · intro absent
    obtain ⟨x,m,e⟩ := Finset.mem_image.mp (ok c i hi)
    obtain ⟨u,j,⟨_,rfl⟩|rfl⟩ := orientation h m
    · rw [refU] at e
      obtain ⟨rfl,eq⟩ := edge_key S e.symm
      obtain rfl := eq hi
      exact (absent m).elim
    · rw [refV] at e
      obtain ⟨same,eq⟩ := edge_key S e.symm
      obtain rfl := eq hi
      rwa [same,bf]

theorem uniform (h : (graph C).Packing P) (ok : Intact S P t) :
    ∀ i, (V S t 0 ∈ P) = (V S t i ∈ P) := by
  apply propagate (fun i => V S t i ∈ P)
  intro i a
  exact ⟨propext ((forced h ok .ac i a).trans (forced h ok .ab i a).symm),
    propext ((forced h ok .ac i a).trans (forced h ok .bc i a).symm)⟩

theorem intact_V (h : (graph C).Packing P) (ok : Intact S P t)
    {i} (m : V S t i ∈ P) : t ∈ selected S P := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j => ?_⟩
  rw [← uniform h ok j,uniform h ok i]
  exact m

end CubicHP.Patch
