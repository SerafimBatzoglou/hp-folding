module

public import SquareFold.DrawingHistory

/-! Cut coordinates may increase in either direction on the word.
Use forward indices for the intermediate layout, then transport the
entire walk back to the original indexing. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung

variable {w : Word}

def backwards (f : Fold w) : Fold w where
  pos i := f.pos i.rev
  unique := f.unique.comp Fin.rev_injective
  step i j h := by
    apply adj_symm
    apply f.step
    rw [Fin.val_rev,Fin.val_rev]
    omega

def reversePair (p : Idx w × Idx w) := (p.2.rev,p.1.rev)

theorem reversePair_inj : Function.Injective (reversePair (w := w)) := by
  intro p q h
  simp only [reversePair,Prod.mk.injEq] at h
  exact Prod.ext (Fin.rev_injective h.2) (Fin.rev_injective h.1)

theorem backwards_paid (f : Fold w) (t : Finset (Idx w)) :
    paid (backwards f) t = paid f (t.image Fin.rev) := by
  have eq : (ordered (backwards f) t).image reversePair = ordered f (t.image Fin.rev) := by
    ext ⟨i,j⟩
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,q,ab'⟩ := Finset.mem_image.mp h
      rw [← ab']
      obtain ⟨ab,l,v⟩ := Finset.mem_filter.mp q
      obtain ⟨a',b'⟩ := Finset.mem_product.mp ab
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ b',
        Finset.mem_image_of_mem _ a'⟩,?_,adj_symm v⟩
      simp only [reversePair,Fin.val_rev] at l ⊢
      omega
    intro h
    obtain ⟨ij,l,v⟩ := Finset.mem_filter.mp h
    obtain ⟨a,b⟩ := Finset.mem_product.mp ij
    obtain ⟨x,m,e⟩ := Finset.mem_image.mp a
    obtain ⟨y,n,u⟩ := Finset.mem_image.mp b
    change x.rev=i at e
    change y.rev=j at u
    subst i j
    refine Finset.mem_image.mpr ⟨(y,x),Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨n,m⟩,?_,adj_symm v⟩,rfl⟩
    dsimp only at l ⊢
    rw [Fin.val_rev,Fin.val_rev] at l
    omega
  rw [← count_ordered,← count_ordered,← eq,Finset.card_image_of_injective _ reversePair_inj]

def readSites (rev : Bool) (t : Finset (Idx w)) := if rev then t.image Fin.rev else t
def restoreWalk (rev : Bool) (f : Fold w) := if rev then backwards f else f

theorem restore_paid (rev : Bool) (f : Fold w) (t : Finset (Idx w)) :
    paid (restoreWalk rev f) t = paid f (readSites rev t) := by
  cases rev
  · rfl
  exact backwards_paid _ _

end SquareFold.Drawing
