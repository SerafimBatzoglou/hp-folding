module

public import SquareFold.MassScan

/-! In a run of isolated X sites none of the doubles can use
the pair starts paying for Y sites with two X neighbors. -/
@[expose] public section
namespace SquareFold.Units
open SquareHP Middle Large

theorem retained_bound {s t R : Finset ℤ} (sub : R ⊆ s)
    (free : ∀ z ∈ R, -z ∉ t ∧ -z-2 ∉ t) :
    (marks s t).card + 2*(pairs R).card ≤
      2*(pairs s).card + (long s t).card + (longBoth s t).card := by
  let U := pairs s ∩ R
  let V := pairs s \ R
  have inside : (pairs R).card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun x => if x ∈ pairs s then x else x+2)
    · intro x i
      change (if x ∈ pairs s then x else x+2) ∈ pairs s ∩ R
      split
      · exact Finset.mem_inter.mpr ⟨by assumption,start i⟩
      rename_i no
      exact Finset.mem_inter.mpr ⟨by_contra fun e => no
        ((criterion _ _).mpr ⟨sub (start i),sub (finish i),e⟩),finish i⟩
    intro x hx y hy e
    have := separate hx hy
    dsimp only at e
    split_ifs at e <;> omega
  have cover : marks s t ⊆ (V ∪ V.image (fun x => x+2)) ∪ (long s t ∪ longBoth s t) := by
    intro x i
    obtain ⟨a,b⟩ := Finset.mem_filter.mp i
    by_cases h : x-2 ∈ s
    · apply Finset.mem_union_left
      by_cases p : x ∈ pairs s
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨p,fun k => (free x k).1 b⟩)
      have m : x-2 ∈ pairs s := by
        rw [criterion,show x-2+2=x by omega]
        exact ⟨h,a,p⟩
      have n : x-2 ∉ R := fun k => (free _ k).2 (by rwa [show -(x-2)-2 = -x by omega])
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨_,Finset.mem_sdiff.mpr ⟨m,n⟩,by omega⟩)
    exact Finset.mem_union_right _ (long_first_iff.mpr ⟨i,h⟩)
  have := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have := Finset.card_union_le V (V.image fun x => x+2)
  have := Finset.card_union_le (long s t) (longBoth s t)
  have := Finset.card_image_le (s := V) (f := fun z => z+2)
  have eq : V.card + U.card = (pairs s).card := Finset.card_sdiff_add_card_inter _ _
  omega

variable {w : Word} {A B : Finset (Idx w)} {rev : Bool} {u W v : ℤ}

theorem retained_doubles (rev : Bool) (A B : Finset (Idx w)) (u : ℤ) :
    let S := partX rev A B u
    let p := matrix (X rev A) (Y rev B)
    (S.card:ℤ)-units S ≤ (A.card:ℤ)-units A-(population A B rev-(p.A+p.n)+1)/2 := by
  intro S p
  have sub : X rev S ⊆ X rev A := Finset.image_mono _ partX_sub
  have free : ∀ z ∈ X rev S, -z ∉ Y rev B ∧ -z-2 ∉ Y rev B := by
    intro z m
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp m
    have no : ¬ ∃ j ∈ B, Along i j := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    rw [y_image]
    constructor <;> intro b <;> obtain ⟨j,k,e⟩ := Finset.mem_image.mp b <;>
      apply no <;> refine ⟨j,k,?_⟩ <;> cases rev <;>
      simp only [Along,coord,Bool.false_eq_true,↓reduceIte] at e ⊢ <;> omega
  have e := retained_bound sub free
  have x := pair_count (X rev A)
  have z := pair_count (X rev S)
  rw [X_count,X_card] at x z
  simp only [population,p,matrix]
  omega

def RetainPrice (rev : Bool) (A B : Finset (Idx w)) (v : ℤ) : Prop :=
  ∀ u ∈ armB rev B, (bestRun (partX rev A B u) B (partX rev A B u).card:ℤ) ≤ v

theorem RetainPrice.raise {z : ℤ} (h : RetainPrice rev A B v) (a : v ≤ z) :
    RetainPrice rev A B z := fun _ m => (h _ m).trans a

theorem RetainPrice.cap {H : ℤ} (p : RetainPrice rev A B v) (low : v < W)
    (size : W ≤ B.card) (ord : Parts (lengthsX rev A B) H) :
    let z := matrix (X rev A) (Y rev B)
    Parts (lengthsX rev A B) (retained W (A.card-units A) (B.card-units B) H
      (population A B rev) (z.A+z.n)) := by
  intro z
  have k : Parts (lengthsX rev A B) (firstCapX W
      ((A.card:ℤ)-units A-(population A B rev-(z.A+z.n)+1)/2) (B.card-units B)) := by
    apply bins_parts
    intro i m
    have b := p i m
    have t := retained_doubles rev A B i
    have := limits (partX rev A B i)
    have := limits B
    change ((partX rev A B i).card:ℤ) ≤ _
    unfold firstCapX z
    dsimp only [bestRun,bonus] at b
    dsimp only at t
    omega
  exact ⟨ord.pos,fun i m => le_min (ord.cap i m) (k.cap i m)⟩

theorem retain_price (w : Word) (c : ℕ) (rev : Bool) :
    ∃ f : Fold w, RetainPrice rev (arms w c).1 (arms w c).2 (score c f) := by
  let A := (arms w c).1
  let B := (arms w c).2
  let trial := fun i => bestRun (partX rev A B i) B (partX rev A B i).card
  by_cases ne : (armB rev B).Nonempty
  · obtain ⟨u,h,mx⟩ := Finset.exists_max_image _ trial ne
    let S := partX rev A B u
    have sub : S ⊆ A := partX_sub
    have eq : partX rev S B u = S := by
      ext i
      constructor
      · exact fun m => partX_sub m
      intro m
      have z := Finset.mem_filter.mp (show i ∈ partX rev A B u from m)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨m,(Finset.mem_filter.mp z.1).2⟩,z.2⟩
    obtain ⟨f,k⟩ := prefer_left (c := c) sub (Finset.Subset.refl B)
      ((arms_disjoint w c).mono_left sub) h
    change (bestRun S B (partX rev S B u).card:ℤ) ≤ _ at k
    rw [eq] at k
    exact ⟨f,fun i p => (Int.ofNat_le.mpr (mx i p)).trans k⟩
  exact ⟨line w,fun _ m => (ne ⟨_,m⟩).elim⟩

end SquareFold.Units
