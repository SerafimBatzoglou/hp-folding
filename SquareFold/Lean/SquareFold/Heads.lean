module

public import SquareFold.Products

/-! The representative map partitions the selected sites. Its fibers
have exactly the sizes used to price a base pair. -/
@[expose] public section
namespace SquareFold.Units

variable {s : Finset ℤ} {x z : ℤ}

def heads (s : Finset ℤ) := s.filter fun x => x-2 ∉ pairs s

def rep (s : Finset ℤ) (z : ℤ) := if z-2 ∈ pairs s then z-2 else z

def mass (s : Finset ℤ) (x : ℤ) : ℕ := 1 + if x ∈ pairs s then 1 else 0

theorem pair_head (h : x ∈ pairs s) : x ∈ heads s :=
  Finset.mem_filter.mpr ⟨start h,fun e => prior e h⟩

theorem head_mem (h : x ∈ heads s) : x ∈ s := (Finset.mem_filter.mp h).1

theorem rep_mem (h : z ∈ s) : rep s z ∈ heads s := by
  unfold rep
  split
  · exact pair_head ‹_›
  exact Finset.mem_filter.mpr ⟨h,‹_›⟩

theorem rep_eq (h : x ∈ heads s) :
    rep s z = x ↔ z = x ∨ (x ∈ pairs s ∧ z = x+2) := by
  unfold rep
  split
  · rename_i hz
    constructor
    · intro e
      exact Or.inr ⟨e ▸ hz,by omega⟩
    rintro (rfl|⟨_,e⟩)
    · exact ((Finset.mem_filter.mp h).2 hz).elim
    omega
  rename_i hz
  refine ⟨Or.inl,?_⟩
  rintro (e|⟨p,rfl⟩)
  · exact e
  exact (hz (by rw [show x+2-2=x by omega]; exact p)).elim

theorem mass_fiber (h : x ∈ heads s) :
    (s.filter fun z => rep s z = x).card = mass s x := by
  unfold mass
  split
  · rename_i hp
    have eq : (s.filter fun z => rep s z = x) = {x,x+2} := by
      ext z
      simp only [Finset.mem_filter,rep_eq h,Finset.mem_insert,Finset.mem_singleton,hp,true_and]
      refine ⟨And.right,fun e => ⟨?_,e⟩⟩
      rcases e with rfl|rfl
      · exact start hp
      exact finish hp
    rw [eq,Finset.card_pair (by omega : x ≠ x+2)]
  rename_i hn
  have eq : (s.filter fun z => rep s z = x) = {x} := by
    ext z
    simp only [Finset.mem_filter,rep_eq h,hn,false_and,or_false,Finset.mem_singleton]
    exact ⟨And.right,fun e => ⟨e.symm ▸ head_mem h,e⟩⟩
  rw [eq,Finset.card_singleton]

theorem sum_mass (s : Finset ℤ) : ∑ x ∈ heads s, mass s x = s.card := by
  calc
    _ = ∑ x ∈ heads s, (s.filter fun z => rep s z = x).card :=
      Finset.sum_congr rfl fun _ h => (mass_fiber h).symm
    _ = s.card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter,Finset.filter_eq_self.mpr]
      exact fun _ h => rep_mem h

theorem card_heads (s : Finset ℤ) : (heads s).card = count s := by
  have e : ((heads s).filter fun x => x ∈ pairs s) = pairs s := by
    ext x
    rw [Finset.mem_filter]
    exact ⟨And.right,fun h => ⟨pair_head h,h⟩⟩
  have m := sum_mass s
  unfold mass at m
  rw [Finset.sum_add_distrib,← Finset.sum_filter,e] at m
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at m
  have := pair_count s
  omega

end SquareFold.Units
