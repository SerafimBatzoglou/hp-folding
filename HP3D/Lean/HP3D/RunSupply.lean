module

public import HP3D.RunBasis

/-! Availability of adjacent free columns on the two faces. Both truncated and full moments exist even in the presence of mass at unbounded run lengths. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical
noncomputable section

def columns (m : ℕ) := (m+2)/3 + if m = 3 then 1 else 0

def full := inside (fun m => (columns m : ℝ))
def blocked := inside (fun m => (min 3 (columns m) : ℕ))

variable (L : Limit)

theorem total_range (p : ℕ → ℝ) (bound : ∀ m : ℕ, 3 ≤ m → p m ∈ Set.Icc (0:ℝ) (2*(m-2:ℝ)))
    (l : List ℕ) : total l (inside p) ∈ Set.Icc (0:ℝ) (2*(excess l : ℝ)) := by
  unfold total excess
  induction l with
  | nil => simp
  | cons m l ih =>
    have h : selected (inside p) m ∈ Set.Icc (0:ℝ) (2*((m-2:ℕ) : ℝ)) := by
      by_cases a : 3 ≤ m
      · simpa [selected,inside,a,Nat.cast_sub (show 2 ≤ m by omega)] using bound m a
      simp [selected,a]
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
    exact ⟨add_nonneg h.1 ih.1,add_le_add h.2 ih.2⟩

theorem moment (p : ℕ → ℝ) (h : ∀ m : ℕ, 3 ≤ m → p m ∈ Set.Icc (0:ℝ) (2*(m-2:ℝ))) :
    ∃ v ∈ Set.Icc (0:ℝ) 2, Pays L (inside p) v := by
  apply L.converge
  intro t
  rw [in_cost]
  have e : excess (list t) ≤ t.len := by
    unfold list
    have := mass t.block
    have := t.length
    omega
  have u := total_range p h (list t)
  exact ⟨div_nonneg u.1 t.len_pos.le,(div_le_iff₀ t.len_pos).mpr
    (u.2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr e) (by norm_num)))⟩

structure Supply (L : Limit) (χ C : ℝ) : Prop where
  all : Pays L full χ
  cut : Pays L blocked C
  min : 0 ≤ C
  le : C ≤ χ

theorem supply : ∃ χ C, Supply L χ C := by
  have h (m : ℕ) (hm : 3 ≤ m) : (columns m : ℝ) ≤ 2*(m-2:ℝ) := by
    rw [← Nat.cast_ofNat (n:=2),← Nat.cast_sub (show 2 ≤ m by omega)]
    exact_mod_cast (show columns m ≤ 2*(m-2) by unfold columns; split <;> omega)
  obtain ⟨χ,_,a⟩ := moment L (fun m => (columns m:ℝ)) fun m hm => ⟨by positivity,h m hm⟩
  obtain ⟨C,c,b⟩ := moment L (fun m => (min 3 (columns m):ℕ)) fun m hm =>
    ⟨by positivity,(Nat.cast_le.mpr (min_le_right 3 _)).trans (h m hm)⟩
  refine ⟨χ,C,a,b,c.1,b.compare a ?_⟩
  rintro (_|_|_|m) _ <;> simp [inside]

def Covers (L : Limit) (lo hi : ℕ) : Prop := ∃ χ C, Supply L χ C ∧
  1000*C ≤ (1000-lo:ℝ)*χ ∧ (1000-hi:ℝ)*χ ≤ 1000*C

theorem locate : ∃ r ∈ Set.Icc (0:ℝ) 1000, ∀ lo hi : ℕ,
    (lo:ℝ) ≤ r → r ≤ hi → Covers L lo hi := by
  obtain ⟨χ,C,h⟩ := supply L
  have z := h.min.trans h.le
  rcases z.eq_or_lt with e|p
  · refine ⟨0,⟨le_rfl,by norm_num⟩,fun _ _ _ _ => ⟨χ,C,h,?_⟩⟩
    rw [← e,le_antisymm (h.le.trans e.ge) h.min]
    simp
  refine ⟨1000*(χ-C)/χ,⟨div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h.le)) z,
    (div_le_iff₀ p).mpr (by linarith [h.min])⟩,?_⟩
  intro lo hi a b
  rw [le_div_iff₀ p] at a
  rw [div_le_iff₀ p] at b
  exact ⟨χ,C,h,by linarith only [a],by linarith only [b]⟩

end
end HP3D.Profile.Runs
