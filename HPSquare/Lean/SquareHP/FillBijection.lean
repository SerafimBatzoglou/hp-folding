module

public import SquareHP.ReserveSlots
public import Mathlib.Data.Fintype.EquivFin

/-! Extend a prescribed partial injection between two finite sets of
    equal size. This choice is needed only for existence of a drawing. -/
@[expose] public section
namespace SquareHP

theorem fill_bijection {α β : Type} [DecidableEq α] [DecidableEq β]
    {S U : Finset α} {T : Finset β} (f : α → β)
    (card : S.card = T.card) (sub : U ⊆ S)
    (val : Set.MapsTo f (↑U) (↑T)) (inj : Set.InjOn f (↑U)) :
    ∃ g : S ≃ T, ∀ x : S, x.val ∈ U → (g x).val = f x.val := by
  have map : U.image f ⊆ T := by
    intro y t
    obtain ⟨x,h,rfl⟩ := Finset.mem_image.mp t
    exact val h
  have eq : (S \ U).card = (T \ U.image f).card := by
    rw [Finset.card_sdiff_of_subset sub,Finset.card_sdiff_of_subset map,
      Finset.card_image_of_injOn inj,card]
  let b := Finset.equivOfCardEq eq
  let rest (x : S) (h : x.val ∉ U) : ↥(S \ U) :=
    ⟨x.val,Finset.mem_sdiff.mpr ⟨x.property,h⟩⟩
  let g (x : S) : T :=
    if h : x.val ∈ U then ⟨f x.val,val h⟩
    else ⟨(b (rest x h)).val,(Finset.mem_sdiff.mp (b (rest x h)).property).1⟩
  have kept (x : S) (h : x.val ∈ U) : (g x).val = f x.val := by simp only [g,dite_eq_left h]
  have other (x : S) (h : x.val ∉ U) : (g x).val = (b (rest x h)).val := by
    simp only [g,dite_eq_right h]
  have sep (x y : S) (a : x.val ∈ U) (c : y.val ∉ U) : g x ≠ g y := by
    intro same
    have e := congrArg Subtype.val same
    rw [kept x a,other y c] at e
    exact (Finset.mem_sdiff.mp (b (rest y c)).property).2 (Finset.mem_image.mpr ⟨_,a,e⟩)
  have one : Function.Injective g := by
    intro x y same
    have e := congrArg Subtype.val same
    by_cases h : x.val ∈ U
    · by_cases k : y.val ∈ U
      · rw [kept x h,kept y k] at e
        exact Subtype.ext (inj h k e)
      exact False.elim (sep x y h k same)
    by_cases k : y.val ∈ U
    · exact False.elim (sep y x k h same.symm)
    rw [other x h,other y k] at e
    have : rest x h = rest y k := b.injective (Subtype.ext e)
    exact Subtype.ext (congrArg (fun z : ↥(S \ U) => z.val) this)
  have bij := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨one,by rw [Fintype.card_coe,Fintype.card_coe,card]⟩
  exact ⟨Equiv.ofBijective g bij,kept⟩

end SquareHP
