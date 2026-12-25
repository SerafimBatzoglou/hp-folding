module

public import HP3D.SkewPartition

/-! Separate the tilted row supports and count the occupied and missing sites on each face. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

theorem complement (l : List Bool) : holes (l.map (!·))+holes l=l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons,holes_cons,holes_cons,List.length_cons]
    cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_false,Bool.toNat_true] <;> omega

theorem occupancy (l : List Bool) (z X : ℤ) :
    (used l z X).card+holes l = 2*l.length := by
  have e : Function.Injective (fun i : ℕ => site (foot z (X+i) 0)) := by
    intro i j h
    have := (inject h).1
    omega
  rw [used,card_union_of_disjoint _,mask_count,card_image_of_injective _ e,card_range]
  · have := complement l; omega
  apply disjoint_left.mpr
  intro x h y
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  obtain ⟨_,_,_,g⟩ := mem_mask.mp y
  have := (inject g).2
  omega

variable {n s W w : ℕ} {f : Bool} {F G : Fin n → List Bool} {a : Fin n → Fin s}
  {p δ : ℝ} {i : Fin n} {u : Site}

def diagonal (w : ℕ) (f : Bool) (i : Fin n) : ℤ :=
  (if f then -1 else (w:ℤ)-1) + 2*Depth.heightAt f i

def base (F : Fin n → List Bool) (w : ℕ) (f : Bool) (a : Fin n → Fin s) (i : Fin n) :=
  used (F i) (diagonal w f i) (10+1+(a i).val)

def cut (F : Fin n → List Bool) (w : ℕ) (f : Bool) (a : Fin n → Fin s) (i : Fin n) :=
  shifted (F i) (diagonal w f i) 10 i a

def pool (F : Fin n → List Bool) (w : ℕ) (f : Bool) (a : Fin n → Fin s) :=
  univ.biUnion (base F w f a)
def missing (F : Fin n → List Bool) (w : ℕ) (f : Bool) (a : Fin n → Fin s) :=
  univ.biUnion (cut F w f a)

theorem location (h : u ∈ base F w f a i ∪ cut F w f a i) :
    ∃ (x y : ℤ), u=site (foot (diagonal w f i) x y) ∧ 0 ≤ y ∧ y ≤ 1 ∧
      11 ≤ x ∧ x ≤ 10+s+(F i).length := by
  rcases mem_union.mp h with b|b
  · obtain ⟨k,e,t|⟨_,t⟩⟩ := mem_used.mp b
    · exact ⟨_,_,t.symm,by omega,by omega,by omega,by omega⟩
    exact ⟨_,_,t.symm,by omega,by omega,by omega,by omega⟩
  obtain ⟨k,e,_,t⟩ := mem_mask.mp b
  exact ⟨_,_,t.symm,by omega,by omega,by omega,by omega⟩

theorem same {j : Fin n} (h : u ∈ base F w f a i ∪ cut F w f a i)
    (g : u ∈ base F w f a j ∪ cut F w f a j) : i=j := by
  obtain ⟨x,y,rfl,_⟩ := location h
  obtain ⟨t,v,g,_⟩ := location g
  have e := site_injective g
  have b := sum_at (diagonal w f i) x y
  rw [e,sum_at] at b
  unfold diagonal at b
  exact Depth.height_inj f (by omega)

end

end HP3D.Profile.Runs.Skew
