module

public import HP3D.DepthFace

/-! Three distinct central contacts from each interior abscissa above the bottom row. Reference physical coordinates after applying the two frames. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

namespace Interface

def dx (d : Fin 3) : ℤ := if d.val=1 then 1 else 0
def dz (d : Fin 3) : ℤ := if d.val=2 then 1 else 0

abbrev Index3 := ℤ × ℕ × Fin 3

def edge (a : Index3) : Bond :=
  (central false a.1 a.2.1, central true (a.1-dx a.2.2) (a.2.1-dz a.2.2))

theorem inject : Function.Injective edge := by
  rintro ⟨x,i,d⟩ ⟨y,j,e⟩ h
  have a := site_injective (congrArg Prod.fst h)
  have b := site_injective (congrArg Prod.snd h)
  have g := congrFun a 0
  have f := congrFun a 2
  have u := congrFun b 0
  have v := congrFun b 2
  simp only [px,pz] at g f u v
  have xi : i=j := by exact_mod_cast f
  subst y j
  have x' : dx d=dx e := sub_right_inj.mp u
  have z' : dz d=dz e := sub_right_inj.mp v
  have : d=e := by
    apply Fin.ext
    unfold dx at x'
    unfold dz at z'
    split_ifs at x' z' <;> omega
  rw [this]

theorem adjacent (x z : ℤ) (d : Fin 3) :
    Adj (central false x z) (central true (x-dx d) (z-dz d)) := by
  have e : d=0 ∨ d=1 ∨ d=2 := by omega
  unfold central
  change Step _ _
  rcases e with rfl|rfl|rfl <;> norm_num [step_delta,dx,dz] <;> decide

variable {k s W w n : ℕ} {p : ℕ → ℝ} {δ : ℝ} {r t : Fin n → Row k} [NeZero s]

theorem cross (g : ∀ i, Ready p δ W w s (r i)) (h : ∀ i, Ready p δ W w s (t i))
    (v : 0 ≤ p 0 ∧ p 0 ≤ 1) (d : 0 ≤ δ) (x : ℤ) (i : ℕ) (b : Fin 3)
    (u : x ∈ strip W w) (q : i ∈ Ico 1 n) :
    p 0^2-2*δ ≤ expect (fun a : Index n → Fin s =>
      observed (carried w r false a) (carried w t true a) (edge (x,i,b))) := by
  obtain ⟨l,y⟩ := mem_Icc.mp u
  obtain ⟨e,f⟩ := mem_Ico.mp q
  let j : Fin n := ⟨i,f⟩
  let m : Fin n := ⟨((i:ℤ)-dz b).toNat,by unfold dz; split <;> omega⟩
  have := (g j).shifts
  have a₀ := central_visible (x:=x) g j false (by simp [localX]; omega) (by simp [localX]; omega)
  have a₁ := central_visible (x:=x-dx b) h m true
    (by simp [localX,dx]; split <;> omega) (by simp [localX,dx]; split <;> omega)
  have s' : (m.val:ℤ)=i-dz b := by unfold m dz; simp; split <;> omega
  rw [s'] at a₁
  rw [pow_two]
  exact a₀.cross a₁ d v v (by simp) (adjacent _ _ _)

end Interface
end

end HP3D.Profile.Runs.Depth
