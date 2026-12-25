module

public import HP3D.CompactVectorLane
public import HP3D.CompactDual

/-! Arithmetic on sparse affine supports with a checked column range. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace AuditRow
open HP3D.Wide

/-- A packed expression evaluates to v on the fixed real input z. Any illegal
column forces the magnitude check to fail unless its coefficient is zero. -/
def Valid (k n : ℕ) (z : ℕ → ℝ) (b : Block) (v : ℝ) : Prop :=
  b.bound < bias k → ∃ f, Represents k n b f ∧ Tensor.value n z f = v

def blank : Block := ⟨0,0⟩
def variableAt (k n i : ℕ) : Block :=
  if i < n then ⟨(1:ℕ) <<< ((k+1)*i),1⟩ else ⟨0,bias k⟩
def scale (c : ℤ) (b : Block) := if c = 0 then blank else b.times c

variable {k n : ℕ} {z : ℕ → ℝ} {a b : Block} {x y : ℝ}

theorem zero : Valid k n z blank 0 := by
  intro _
  exact ⟨_,Represents.zero k n,by simp [Tensor.value]⟩

theorem single (i : ℕ) : Valid k n z (variableAt k n i) (z i) := by
  unfold variableAt
  split
  · rename_i hi
    intro _
    refine ⟨fun j => if i = j then 1 else 0,⟨?_,?_⟩,?_⟩
    · simp [Wide.encode,mul_ite,mem_range.mpr hi,Nat.shiftLeft_eq,base,pow_mul]
    · intro j _
      change |(if i = j then (1:ℤ) else 0)| ≤ (1:ℤ)
      split <;> simp
    simp [Tensor.value,mul_ite,mem_range.mpr hi]
  intro h
  exact (lt_irrefl _ h).elim

theorem Valid.add (u : Valid k n z a x) (v : Valid k n z b y) :
    Valid k n z (a.plus b) (x+y) := by
  intro h
  change a.bound+b.bound < bias k at h
  obtain ⟨f,uf,rfl⟩ := u (by omega)
  obtain ⟨g,vg,rfl⟩ := v (by omega)
  exact ⟨_,uf.plus vg,by simp [Tensor.value,mul_add,sum_add_distrib]⟩

theorem Valid.sub (u : Valid k n z a x) (v : Valid k n z b y) :
    Valid k n z (a.minus b) (x-y) := by
  intro h
  change a.bound+b.bound < bias k at h
  obtain ⟨f,uf,rfl⟩ := u (by omega)
  obtain ⟨g,vg,rfl⟩ := v (by omega)
  exact ⟨_,uf.minus vg,by simp [Tensor.value,mul_sub,sum_sub_distrib]⟩

theorem Valid.mul (c : ℤ) (u : Valid k n z a x) : Valid k n z (scale c a) (c*x) := by
  unfold scale
  split
  · subst c
    simpa using (zero (k:=k) (n:=n) (z:=z))
  rename_i nz
  intro h
  change c.natAbs*a.bound < bias k at h
  have l : a.bound ≤ c.natAbs*a.bound :=
    Nat.le_mul_of_pos_left a.bound (Int.natAbs_pos.mpr nz)
  obtain ⟨f,t,rfl⟩ := u (l.trans_lt h)
  refine ⟨_,t.times c,?_⟩
  simp only [Tensor.value,Int.cast_mul,mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem Valid.nonneg (p : ∀ i, 0 ≤ z i) (u : Valid k n z a x)
    (h : a.check k n) : 0 ≤ x := by
  have hh := h
  simp only [Block.check,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨f,t,rfl⟩ := u hh.1
  exact sum_nonneg fun i hi => mul_nonneg (p _) (by exact_mod_cast t.result h i (mem_range.mp hi))
end AuditRow
end
end HP3D.Profile.Compact
