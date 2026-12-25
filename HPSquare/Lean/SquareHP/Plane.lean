module

public import SquareHP.Optimum
public import CubicHP.HPInstance

/-! Use the companion walk representation only on the plane z = 0.
    Embed all indices and letters without changing their order. -/
@[expose] public section
namespace SquareHP.Binary

def symbol : Letter → CubicHP.Letter
  | .H => .H
  | .P => .P

def liftWord (w : Word) : CubicHP.Word := w.map symbol

@[simp] theorem lift_length (w : Word) : (liftWord w).length = w.length := List.length_map _

def ix (w : Word) : Idx w ≃ CubicHP.Idx (liftWord w) := finCongr (lift_length w).symm

theorem lift_hs (w : Word) : CubicHP.hs (liftWord w) = (hs w).map (ix w).toEmbedding := by
  ext i
  obtain ⟨j,rfl⟩ := (ix w).surjective i
  rw [CubicHP.mem_hs,Finset.mem_map_equiv]
  simp only [Equiv.symm_apply_apply,mem_hs]
  have e : (liftWord w).get (ix w j) = symbol (w.get j) := by
    simp only [liftWord,List.get_eq_getElem,List.getElem_map]
    rfl
  rw [e]
  cases w.get j <;> simp [symbol]

def embed (p : Site) : CubicHP.Site := (p.1,p.2,0)
def project (p : CubicHP.Site) : Site := (p.1,p.2.1)

theorem project_embed (p : Site) : project (embed p) = p := rfl

theorem embed_project {p : CubicHP.Site} (h : p.2.2 = 0) : embed (project p) = p := by
  simp [embed,project,h.symm]

theorem embed_adj (x y : Site) : CubicHP.Adj (embed x) (embed y) ↔ Adj x y := by
  simp [CubicHP.Adj,CubicHP.dirs,Adj,dirs,embed,Prod.ext_iff]

def Flat {w : CubicHP.Word} (f : CubicHP.Fold w) := ∀ i, (f.pos i).2.2 = 0

instance {w : CubicHP.Word} (f : CubicHP.Fold w) : Decidable (Flat f) := by
  unfold Flat
  infer_instance

end SquareHP.Binary
