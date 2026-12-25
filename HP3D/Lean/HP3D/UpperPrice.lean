module

public import HP3D.Collision

/-! The interval lemma is now unconditional. Scale the remaining price
test using the ordered counts themselves so that it only needs the
incoming-color tests in Trio. -/
@[expose] public section
namespace HP3D.Upper
open FccHP Finset

def initial (t : Trio) (o : Finset Site) := o = crown t.p

instance (t : Trio) (o : Finset Site) : Decidable (initial t o) := by unfold initial; infer_instance

def load (o : Finset Site) (m : ℕ) : ℤ :=
  19*(o.card : ℤ) + occurs Trio.keeps o + 9*occurs Trio.endAt o + 45*occurs Trio.slot o -
    63*(if 0 < m then 1 else 0) - 11*occurs initial o

variable {w : Word} (f : Fold w)

theorem white_card {x : Site} (h : x ∈ f.black) : (white f.black x).card = (f.opps x).card := by
  rw [Fold.opps, FccHP.card_map]
  simp [white,Fold.Opp,h]

theorem loaded :
    19*(f.boundary : ℤ) - 63*blackMarks f ≤
      ∑ x ∈ f.black, load (white f.black x) (f.marks x).card := by
  have a := ray_bound f.black
  change 11*(flags f.black initial).card ≤ _ at a
  have e : (∑ x ∈ f.black, (white f.black x).card) = f.boundary :=
    Finset.sum_congr rfl fun _ h => white_card f h
  have q : (∑ x ∈ f.black, load (white f.black x) (f.marks x).card) =
      19*((∑ x ∈ f.black, (white f.black x).card) : ℕ) +
      ((flags f.black Trio.keeps).card : ℤ) + 9*(flags f.black Trio.endAt).card +
      45*(flags f.black Trio.slot).card - 63*blackMarks f - 11*(flags f.black initial).card := by
    simp only [load,sum_sub_distrib,sum_add_distrib,← mul_sum,flags_card,blackMarks,
      Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [q,e]
  omega

def Aggregate : Prop := ∀ {w : Word} (f : Fold w),
  4*(∑ x ∈ f.black, load (white f.black x) (f.marks x).card) ≤ 2976*(f.deficit : ℤ)

theorem of_aggregate (h : Aggregate) : Halo := by
  apply halo
  intro w f
  have a := h f
  have b := loaded f
  omega

theorem remaining (h : Aggregate) (lower : Homogeneous) : ThreeQuarters :=
  two_estimates (of_aggregate h) lower

end HP3D.Upper
