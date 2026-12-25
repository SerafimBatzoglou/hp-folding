module

public import HP3D.Wide

/-! Degree nine on the two-face FCC slab. Deleting a station
costs at most nine geometric edges, regardless of further holes. -/
@[expose] public section
namespace HP3D.Lower
open FccHP Grid Finset

theorem bar_mem {w : ℕ} {p : Cell} {y z : ℤ} :
    site p ∈ bar 0 y z w ↔ 0 ≤ p 0 ∧ p 0 ≤ w ∧ p 1 = y ∧ p 2 = z := by
  constructor
  · intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    rw [← site_injective e]
    simp only [px,py,pz,zero_add]
    rw [mem_range] at hi
    exact ⟨by omega,by omega,trivial,trivial⟩
  rintro ⟨a,b,c,d⟩
  apply mem_image.mpr
  exact ⟨(p 0).toNat,mem_range.mpr (by omega),congrArg site
    (extCell (by simp; omega) c.symm d.symm)⟩

theorem wall_mem {w n : ℕ} {p : Cell} {z : ℤ} :
    site p ∈ wall w z n ↔ 0 ≤ p 0 ∧ p 0 ≤ w ∧ (p 1 = 0 ∨ p 1 = 1) ∧
      z ≤ p 2 ∧ p 2 ≤ z+n := by
  induction n generalizing z with
  | zero => simp only [wall,panel,mem_union,bar_mem]; omega
  | succ n ih =>
    rw [wall,mem_union,ih,panel,mem_union,bar_mem,bar_mem]
    omega

theorem wall_site {w n : ℕ} {z : ℤ} {a : Site} (h : a ∈ wall w z n) :
    ∃ p, site p = a ∧ (p 1 = 0 ∨ p 1 = 1) := by
  have q : OnFCC a := by
    induction n generalizing z with
    | zero =>
      rw [wall,panel,mem_union] at h
      rcases h with h|h <;> obtain ⟨i,_,rfl⟩ := mem_image.mp h <;> exact site_lattice _
    | succ n ih =>
      rw [wall,mem_union] at h
      rcases h with h|h
      · rw [panel,mem_union] at h
        rcases h with h|h <;> obtain ⟨i,_,rfl⟩ := mem_image.mp h <;> exact site_lattice _
      exact ih h
  refine ⟨cell a,site_cell q,?_⟩
  have e : site (cell a) ∈ wall w z n := by rwa [site_cell q]
  exact (wall_mem.mp e).2.2.1

def planeDirs (y : ℤ) := dirs.filter fun d => 2*y + twice d 1 = 0 ∨ 2*y + twice d 1 = 2
def fan (p : Cell) := (planeDirs (p 1)).image (site p + ·)

theorem nine {p : Cell} (h : p 1 = 0 ∨ p 1 = 1) : (fan p).card = 9 := by
  rw [fan,card_image_of_injective _ (add_right_injective _)]
  rcases h with h|h <;> rw [h] <;> decide +kernel

theorem common_dir {p q : Cell} (h : Step p q) (e : q 1 = 0 ∨ q 1 = 1) :
    site q ∈ fan p := by
  refine mem_image.mpr ⟨site q-site p,mem_filter.mpr ⟨h,?_⟩,add_sub_cancel _ _⟩
  rw [← site_sub,twice_site,Pi.sub_apply]
  omega

theorem max_degree {w n : ℕ} {z : ℤ} {a : Site} (h : a ∈ wall w z n) :
    (FccHP.star a ∩ wall w z n).card ≤ 9 := by
  obtain ⟨p,rfl,t⟩ := wall_site h
  rw [← nine t]
  apply card_le_card
  intro b hb
  obtain ⟨q,rfl,e⟩ := wall_site (mem_inter.mp hb).2
  exact common_dir (mem_star.mp (mem_inter.mp hb).1) e

theorem inner_degree {w n : ℕ} {z : ℤ} {p : Cell} (x : 1 ≤ p 0) (y : p 0 < w)
    (b : p 1 = 0 ∨ p 1 = 1) (l : z < p 2) (r : p 2 < z+n) :
    9 ≤ (FccHP.star (site p) ∩ wall w z n).card := by
  rw [← nine b]
  apply card_le_card
  intro a ha
  obtain ⟨d,h,rfl⟩ := mem_image.mp ha
  obtain ⟨u,v⟩ := mem_filter.mp h
  have hd : site (cell d) = d := site_cell ((show ∀ t ∈ dirs, OnFCC t by decide) _ u)
  have adj := adj_add u (site p)
  refine mem_inter.mpr ⟨mem_star.mpr adj,?_⟩
  have e : Step p (p+cell d) := by rw [Step,site_add,hd]; exact adj
  have sx := e.bound 0
  have sz := e.bound 2
  have sy := twice_site (cell d) 1
  rw [hd] at sy
  rw [← hd,← site_add,wall_mem]
  simp only [Pi.add_apply] at *
  omega

theorem remove {S B : Finset Site} {k : ℕ} (h : Near S B k)
    (deg : ∀ x ∈ S, (FccHP.star x ∩ S).card ≤ 9) : volume S ≤ volume B + 18*k := by
  let U := S ∩ B
  let D := S \ B
  have eq : U ∪ D = S := by ext; simp [U,D]
  have d : Disjoint U D := by
    apply disjoint_left.mpr
    intro _ t v
    exact (mem_sdiff.mp v).2 (mem_inter.mp t).2
  have cost : links D S ≤ 9*k := by
    obtain ⟨A,u,r⟩ := h
    have s : D ⊆ A := by
      intro x e
      obtain ⟨g,w⟩ := mem_sdiff.mp e
      exact (mem_union.mp (r g)).resolve_left w
    have := (card_le_card s).trans u
    unfold links
    calc
      _ ≤ ∑ _x ∈ D, 9 := sum_le_sum fun x hx => deg x (mem_sdiff.mp hx).1
      _ = D.card*9 := by simp
      _ ≤ _ := by omega
  have v := volume_mono (show U ⊆ B from inter_subset_right)
  have pay := volume_union d
  rw [eq] at pay
  have t := links_union d D
  rw [eq,links_comm S D] at t
  change links D S = links U D + volume D at t
  omega

end HP3D.Lower
