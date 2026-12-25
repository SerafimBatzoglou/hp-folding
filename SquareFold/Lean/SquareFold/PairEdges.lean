module

public import SquareFold.TerminalPair

/-! Count the edges between two actual units in their own reading
coordinates. A backbone step has coordinate sum zero or minus two. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP

def between (s t : Finset ℤ) (x y : ℤ) :=
  (s ×ˢ t).filter fun p => rep s p.1 = x ∧ rep t p.2 = y ∧ (p.1+p.2 = 0 ∨ p.1+p.2 = -2)

variable {w : Word}

theorem step_test (rev : Bool) (i j : Idx w) :
    Along i j ↔ coord rev i + (-1-coord rev j) = 0 ∨
      coord rev i + (-1-coord rev j) = -2 := by
  cases rev <;> simp only [Along,coord,Bool.false_eq_true,↓reduceIte] <;> omega

theorem touches_eq (rev : Bool) (s t : Finset (Idx w)) (x y : ℤ) :
    touches rev s t (x,-1-y) = (between (X rev s) (Y rev t) x y).card := by
  apply Finset.card_bij (fun p _ => (coord rev p.1,-1-coord rev p.2))
  · intro p h
    obtain ⟨a,e⟩ := Finset.mem_filter.mp h
    obtain ⟨m,g⟩ := Finset.mem_filter.mp a
    obtain ⟨i,j⟩ := Finset.mem_product.mp m
    simp only [edgePair,Prod.mk.injEq] at e
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨_,i,rfl⟩,?_⟩,e.1,?_,
      (step_test rev _ _).mp g⟩
    · exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨_,j,rfl⟩,rfl⟩
    dsimp
    omega
  · intro p _ q _ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (coord_inj rev e.1) (coord_inj rev (by omega))
  rintro ⟨u,v⟩ h
  obtain ⟨m,rx,ry,g⟩ := Finset.mem_filter.mp h
  obtain ⟨a,b⟩ := Finset.mem_product.mp m
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp b
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
  exact ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hi,hj⟩,(step_test rev i j).mpr g⟩,
    Prod.ext rx (congrArg (fun a : ℤ => -1-a) ry)⟩,rfl⟩

variable {s t : Finset ℤ} {x y u v : ℤ}

theorem pair_members (hx : x ∈ heads s) (hy : y ∈ heads t) :
    (u,v) ∈ between s t x y ↔
      (u=x ∨ (x ∈ pairs s ∧ u=x+2)) ∧ (v=y ∨ (y ∈ pairs t ∧ v=y+2)) ∧
      (u+v=0 ∨ u+v= -2) := by
  simp only [between,Finset.mem_filter,Finset.mem_product,rep_eq hx,rep_eq hy]
  refine ⟨And.right,fun h => ⟨⟨?_,?_⟩,h⟩⟩
  · rcases h.1 with rfl|⟨p,rfl⟩
    · exact head_mem hx
    exact finish p
  rcases h.2.1 with rfl|⟨p,rfl⟩
  · exact head_mem hy
  exact finish p

theorem close_cost (hx : x ∈ heads s) (hy : y ∈ heads t) (e : x+y = -2)
    (p : x ∈ pairs s ∨ y ∈ pairs t) :
    2 + mass s x * mass t y = 2*(between s t x y).card := by
  by_cases a : x ∈ pairs s
  · by_cases b : y ∈ pairs t
    · have eq : between s t x y = {(x,y),(x+2,y),(x,y+2)} := by
        ext ⟨u,v⟩
        simp only [pair_members hx hy,a,b,true_and,Finset.mem_insert,Finset.mem_singleton,
          Prod.mk.injEq]
        omega
      rw [eq,Finset.card_insert_of_notMem,Finset.card_pair]
      · simp [mass,a,b]
      · simp
      simp
    have eq : between s t x y = {(x,y),(x+2,y)} := by
      ext ⟨u,v⟩
      simp only [pair_members hx hy,a,b,true_and,false_and,or_false,Finset.mem_insert,
        Finset.mem_singleton,Prod.mk.injEq]
      omega
    rw [eq,Finset.card_pair (by simp)]
    simp [mass,a,b]
  have b := p.resolve_left a
  have eq : between s t x y = {(x,y),(x,y+2)} := by
    ext ⟨u,v⟩
    simp only [pair_members hx hy,a,b,true_and,false_and,or_false,Finset.mem_insert,
      Finset.mem_singleton,Prod.mk.injEq]
    omega
  rw [eq,Finset.card_pair (by simp)]
  simp [mass,a,b]

theorem deep_cost (hx : x ∈ heads s) (hy : y ∈ heads t) (e : x+y = -4)
    (a : x ∈ pairs s) (b : y ∈ pairs t) :
    2 + mass s x * mass t y = 2*(between s t x y).card := by
  have eq : between s t x y = {(x+2,y),(x,y+2),(x+2,y+2)} := by
    ext ⟨u,v⟩
    simp only [pair_members hx hy,a,b,true_and,Finset.mem_insert,Finset.mem_singleton,
      Prod.mk.injEq]
    omega
  rw [eq,Finset.card_insert_of_notMem,Finset.card_pair]
  · simp [mass,a,b]
  · simp
  simp

end SquareFold.Units
