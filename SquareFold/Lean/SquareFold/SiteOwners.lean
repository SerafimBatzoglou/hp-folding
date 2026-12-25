module

public import SquareFold.SiteDispatch

/-! Both lists of isolated sites are the same finite-set construction
in the inward coordinates of the arm that owns the gap. -/
@[expose] public section
namespace SquareFold.Sites
open SquareHP SquareFold.Units

def pool (s t : Finset ℤ) (a : ℤ) :=
  (reflect (-1) t).filter fun z => predecessor (heads s) z = a ∧
    ∀ j ∈ s, z ≠ j+1 ∧ j ≠ z+1

structure Owned (s t : Finset ℤ) (a z : ℤ) : Prop where
  mem : -1-z ∈ t
  owner : predecessor (heads s) z = a
  free : ∀ j ∈ s, z ≠ j+1 ∧ j ≠ z+1

variable {s t : Finset ℤ} {a z : ℤ} {w : Word}

theorem in_pool : z ∈ pool s t a ↔ Owned s t a z := by
  rw [pool,Finset.mem_filter,reflected]
  exact ⟨fun ⟨i,j,q⟩ => ⟨i,j,q⟩,fun h => ⟨h.mem,h.owner,h.free⟩⟩

theorem pool_image (A B : Finset (Idx w)) (f : Idx w → ℤ) (a : ℤ)
    (near : ∀ i j, Along i j ↔ (f i = f j+1 ∨ f j = f i+1))
    (l : s = A.image f) (r : reflect (-1) t = B.image f) :
    pool s t a = ((isolated B A).filter fun i => predecessor (heads s) (f i) = a).image f := by
  ext z
  rw [pool,Finset.mem_filter,r]
  constructor
  · rintro ⟨i,g,e⟩
    obtain ⟨u,h,rfl⟩ := Finset.mem_image.mp i
    refine Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨h,?_⟩,g⟩,rfl⟩
    rintro ⟨j,hj,c⟩
    have q := e (f j) (l.symm ▸ Finset.mem_image_of_mem f hj)
    exact (near u j |>.mp c).elim q.1 q.2
  intro h
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨p,g⟩ := Finset.mem_filter.mp hu
  obtain ⟨i,e⟩ := Finset.mem_filter.mp p
  refine ⟨Finset.mem_image_of_mem f i,g,?_⟩
  intro z hz
  rw [l] at hz
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
  have q : ¬ Along u j := fun v => e ⟨j,hj,v⟩
  exact not_or.mp (mt (near u j).mpr q)

variable (rev : Bool) (A B : Finset (Idx w))

theorem poolY (x : ℤ) : (pool (X rev A) (Y rev B) x).card = outY rev A B x := by
  have e := pool_image (s := X rev A) (t := Y rev B) A B (coord rev) x
    (by intro i j; unfold Along coord; split <;> omega) rfl (twice _ _)
  rw [e,Finset.card_image_of_injective _ (coord_inj rev)]
  rfl

theorem poolX (y : ℤ) : (pool (Y rev B) (X rev A) (-1-y)).card = outX rev A B y := by
  let f : Idx w → ℤ := fun i => -1-coord rev i
  have inj : Function.Injective f := by
    intro i j e
    exact coord_inj rev (by unfold f at e; omega)
  have l (T : Finset (Idx w)) : Y rev T = T.image f := by
    rw [Y,reflect,X,Finset.image_image]
    rfl
  rw [pool_image B A f _ (by intro i j; unfold Along f coord; split <;> omega)
    (l B) (l A),Finset.card_image_of_injective _ inj,outX]
  congr 1
  apply Finset.filter_congr
  intro i _
  unfold ownerX f
  omega

def volume (s t : Finset ℤ) (p : ℤ × ℤ) :=
  min (pool s t p.1).card (pool t s (-1-p.2)).card

theorem amount (m : Bool) :
    insertion rev A B (if m then -1 else 2) =
      fun p => Replay.blockCost m (volume (X rev A) (Y rev B) p) := by
  funext p
  rw [Replay.insertion_eq,volume,poolY,poolX]

end SquareFold.Sites
