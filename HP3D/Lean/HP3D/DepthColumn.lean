module

public import HP3D.DepthExtract

/-! A column is an interval of integer heights. Count its internal edges and both kinds of edges to the next column by interval overlaps. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Returns.Face

def pointAt (x z : ℤ) (i : ℕ) := site (pt x i z)
def column (x z : ℤ) (l h : ℕ) := (Ico l h).image (pointAt x z)

variable {x z : ℤ} {l h i j : ℕ}

theorem inject (x z : ℤ) : Function.Injective (pointAt x z) := by
  intro a b e
  simpa using congrFun (site_injective e) 1

theorem spot (a : l ≤ i) (b : i < h) : pointAt x z i ∈ column x z l h :=
  mem_image_of_mem _ (mem_Ico.mpr ⟨a,b⟩)

theorem inside (x z : ℤ) (l h : ℕ) :
    2*(h-l-1) ≤ volume (column x z l h) := by
  let I := Ico l (h-1)
  let A := I.image (fun i => (pointAt x z i,pointAt x z (i+1)))
  have d : Directed A (column x z l h) := by
    apply directed_image (f:=pointAt x z) (g:=fun i => pointAt x z (i+1))
    · intro i e
      obtain ⟨a,b⟩ := mem_Ico.mp e
      refine ⟨spot a (by omega),spot (by omega) (by omega),?_⟩
      unfold pointAt
      rw [Nat.cast_add,Nat.cast_one]
      exact Returns.Face.vertical ..
    intro i _ j _ a b
    have := inject x z a
    have := inject x z b
    omega
  have c : A.card=h-l-1 := by
    rw [show A=I.image (fun i => (pointAt x z i,pointAt x z (i+1))) from rfl,
      card_image_of_injective _ (by intro i j e; exact inject x z (congrArg Prod.fst e))]
    unfold I
    rw [Nat.card_Ico]; omega
  rw [← c]
  exact d.volume_le

def common (l h r g a : ℕ) := Ico (max (l-a) r) (min (h-a) g)

def pairAt (x z : ℤ) (a i : ℕ) := (pointAt x z (i+a),pointAt (x+1) z i)

theorem pair_eq {a b : ℕ} (e : pairAt x z a i=pairAt x z b j) : a=b ∧ i=j := by
  have c := inject x z (show pointAt x z (i+a)=pointAt x z (j+b) from congrArg Prod.fst e)
  have d := inject (x+1) z (show pointAt (x+1) z i=pointAt (x+1) z j from congrArg Prod.snd e)
  omega

theorem horizontal (x z : ℤ) (l h r g : ℕ) :
    (common l h r g 0).card+(common l h r g 1).card ≤
      links (column x z l h) (column (x+1) z r g) := by
  let A (a : ℕ) := (common l h r g a).image (pairAt x z a)
  have size (a : ℕ) : (A a).card=(common l h r g a).card :=
    card_image_of_injective _ (fun _ _ e => (pair_eq e).2)
  have d : Disjoint (A 0) (A 1) := by
    apply disjoint_left.mpr
    intro p h g
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,e⟩ := mem_image.mp g
    exact (by decide : (1:ℕ)≠0) (pair_eq e).1
  have sub (a : ℕ) (e : a=0 ∨ a=1) :
      A a ⊆ Lower.bonds (column x z l h) (column (x+1) z r g) := by
    intro p h'
    obtain ⟨i,t,rfl⟩ := mem_image.mp h'
    obtain ⟨u,v⟩ := mem_Ico.mp t
    unfold pairAt
    refine bond_mem.mpr ⟨spot (by omega) (by omega),spot (by omega) (by omega),?_⟩
    rcases e with rfl|rfl
    · exact across ..
    unfold pointAt
    rw [Nat.cast_add,Nat.cast_one]
    change Step _ _
    simp [step_delta]
    decide
  rw [← size 0,← size 1,← card_union_of_disjoint d,← bonds_card]
  exact card_le_card (union_subset (sub 0 (.inl rfl)) (sub 1 (.inr rfl)))

end HP3D.Profile.Runs.Depth
