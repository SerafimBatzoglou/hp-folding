module
public import TriAPX.Cells

/-! Long intervals use a concatenation of the greedily selected
blocks. Every group off the diagonal is a common subsequence of
two different blocks. -/
@[expose] public section
namespace TriAPX.Code
open Finset

variable {M : Pairs} {a b c h n : ℕ} {g : ℕ × ℕ} {f : ℕ → Tile h}

def concat (f : ℕ → Tile h) (i : ℕ) := read (f (i/h)) (i%h)

theorem off_diagonal (sep : Separated f n) (hp : 0 < h)
    (m : Chain M) (u : Split M a b c) (cn : c ≤ n)
    (eq : ∀ e ∈ M, concat f e.1 = concat f e.2)
    (hg : g ∈ cells M h) (ne : g ≠ (b/h,b/h)) :
    64 * (group M h g).card < h := by
  have bds := cell_range u hg
  have lt : g.1 < g.2 := by
    simp only [Ne,Prod.ext_iff] at ne
    omega
  have gn : g.2 < n := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hg
    exact lt_of_le_of_lt (Nat.div_le_self _ _) ((u x hx).2.2.2.trans_le cn)
  obtain ⟨ord,size⟩ := group_embed m h g
  rw [←size]
  apply (sep _ _ lt gn).bound ord
  · intro v hv
    obtain ⟨e,_,rfl⟩ := mem_image.mp hv
    exact ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩
  intro v hv
  obtain ⟨e,he,rfl⟩ := mem_image.mp hv
  obtain ⟨t,rfl⟩ := mem_filter.mp he
  exact eq _ t

theorem long_intervals (sep : Separated f n) (hp : 0 < h)
    (m : Chain M) (u : Split M a b c) (cn : c ≤ n)
    (eq : ∀ e ∈ M, concat f e.1 = concat f e.2)
    (big : 32*h ≤ c-a) : 16*M.card < c-a := by
  let d := (b/h,b/h)
  let J := (cells M h).erase d
  have sub : M ⊆ group M h d ∪ J.biUnion (group M h) := by
    intro e he
    by_cases t : cell h e = d
    · exact mem_union_left _ (mem_filter.mpr ⟨he,t⟩)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨_,mem_erase.mpr ⟨t,mem_image_of_mem _ he⟩,mem_filter.mpr ⟨he,rfl⟩⟩)
  have card := (card_le_card sub).trans (card_union_le _ _)
  have first := group_short m hp d
  have rest : (J.biUnion (group M h)).card ≤ J.card * (h/64) := by
    refine card_biUnion_le_card_mul _ _ _ ?_
    intro g hg
    obtain ⟨ne,hit⟩ := mem_erase.mp hg
    have t := off_diagonal sep hp m u cn eq hit ne
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    rw [Nat.mul_comm]
    exact t.le
  have cnt := cell_count m u (by omega) hp
  have j : J.card ≤ (cells M h).card := card_le_card (erase_subset ..)
  have z := (Nat.mul_le_mul_left h j).trans cnt
  have y := Nat.mul_le_mul_right J.card (Nat.mul_div_le h 64)
  rw [Nat.mul_assoc,Nat.mul_comm (h/64)] at y
  omega

end TriAPX.Code
