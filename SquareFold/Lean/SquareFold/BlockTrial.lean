module

public import SquareFold.BlockOutside

/-! Convert the two arcs back to word indices. The split is halfway
around the X units, independently of the target score. -/
@[expose] public section
namespace SquareFold.Units.Arc
open SquareHP Middle

variable {w : Word} {c : ℕ} {rev : Bool} {A : Finset (Idx w)}
    {s t R : Finset ℤ} {u : ℤ}

theorem indices (h : s ⊆ X rev A) : ∃ T ⊆ A, X rev T = s := by
  refine ⟨A.filter fun i => coord rev i ∈ s,Finset.filter_subset _ _,?_⟩
  unfold X
  rw [← Finset.filter_image (p := fun x => x ∈ s)]
  ext x
  rw [Finset.mem_filter]
  exact ⟨And.right,fun m => ⟨h m,m⟩⟩

theorem Safe.trial (ok : Safe s t)
    (l : s ⊆ X rev (arms w c).1) (r : t ⊆ X rev (arms w c).2) :
    ∃ f : Fold w, ∀ W k : ℤ, score c f < W → blockTarget W k ≤ count s →
      2*(count t:ℤ)-t.card ≤ k+2 → Outside W k s.card (count s) t.card (count t) := by
  obtain ⟨A,a,rfl⟩ := indices l
  obtain ⟨B,b,rfl⟩ := indices r
  have no : ∀ i ∈ A, ∀ j ∈ B, ¬ Along i j := by
    intro i m j n edge
    have := ok.free _ (Finset.mem_image_of_mem _ m) _ (Finset.mem_image_of_mem _ n)
    have := signed_bond rev edge
    omega
  obtain ⟨f,earned⟩ := block_witness a b (rev := rev) ok.ordered no
  refine ⟨f,?_⟩
  simp only [X_card,X_count]
  intro W k low large few
  exact outside_of_score large few (earned.trans_lt low)

theorem Gap.trial (g : Gap s R u) (h : EvenSpace s) (j : EvenSpace t)
    (ne : R.Nonempty) (sub : R ⊆ t) (d : Disjoint s t)
    (l : s ⊆ X rev (arms w c).1) (r : t ⊆ X rev (arms w c).2) :
    ∃ f : Fold w, ∀ W : ℤ, score c f < W →
      3*((s.card:ℤ)-count s) ≤ W →
      2*blockTarget W (2*(count t:ℤ)-t.card) ≤ count s →
      (R.card:ℤ) ≤ 2*(W-1)-t.card-(s.card-count s)+1 := by
  have pos : 0 < (heads s).card := Finset.card_pos.mpr ⟨_,g.head⟩
  obtain ⟨v,a,z⟩ := cut (heads s) (u+1) (n := (heads s).card/2) (by omega)
  obtain ⟨p,i,q,b,e⟩ := extremes ne v
  have n : v ∉ t := Finset.disjoint_left.mp d (head_mem a)
  obtain ⟨f,first⟩ := (g.early_safe h a i t).trial
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  obtain ⟨f',second⟩ := (g.late_safe h a b n).trial
    ((Finset.filter_subset _ _).trans l) ((Finset.filter_subset _ _).trans r)
  refine ⟨selectFold c f f',?_⟩
  intro W low few size
  rw [select_score] at low
  have := early_units s u v
  have := late_units s u v
  rw [card_heads] at z
  have one := first W (2*(count t:ℤ)-t.card) (by omega) (by omega) (back_clip j n p)
  have two := second W (2*(count t:ℤ)-t.card) (by omega) (by omega) (front_clip j v q)
  have := both_sites s u v
  have := total_outside sub i e fun y hy => (g.space y hy v (head_mem a)).2.2
  have := two_blocks (r := (R.card:ℤ)+2) (L := t.card) one two few (by omega) (by omega)
  omega

end SquareFold.Units.Arc
