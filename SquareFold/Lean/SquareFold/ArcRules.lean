module

public import SquareFold.ArcEntry

/-! Connect the half-contact drawing target to each computed part.
The opening price bound holds even if a cut starts on an insertion. -/
@[expose] public section
namespace SquareFold.Alignment
open Match

variable {m : Offer}

theorem insert_start {u : Bool} {x y : ℤ} {a b : Option (Ending ℤ)}
    (e : insertEnd u x y a b = some m) : m.charge ≤ startPrice m := by
  cases a <;> cases b <;> simp only [insertEnd,reduceCtorEq] at e
  split_ifs at e <;> simp only [Option.some.injEq] at e
  all_goals subst m; simp [startPrice]

theorem tax_lower (u : Bool) (a : Option (Ending ℤ)) (t : Stamp) :
    0 ≤ opt (tax u) (a.map Ending.run) (some t) := by
  cases a with
  | none => exact le_rfl
  | some p =>
    simp only [opt,Option.map_some,tax,lost,win]
    split_ifs <;> omega

theorem emit_start {sa sb : ℤ → Bool} {u : Bool} {x y : Cell ℤ ℤ}
    (e : emit sa sb u x y = some m) : m.charge ≤ startPrice m := by
  cases x with
  | plain x a =>
    cases y with
    | plain y b => exact insert_start e
    | marked y t i =>
      simp only [emit,Option.some.injEq] at e
      subst m
      exact sub_le_self _ (tax_lower _ _ _)
  | marked x t i =>
    cases y with
    | plain y b =>
      simp only [emit,Option.some.injEq] at e
      subst m
      exact sub_le_self _ (tax_lower _ _ _)
    | marked y s j =>
      rw [emit] at e
      split at e <;> simp only [Option.some.injEq] at e <;> subst m <;> exact le_rfl

theorem offers_start {A B : Reading ℤ ℤ} {u : Bool} {k : ℕ} (e : m ∈ A.offers B u k) :
    m.charge ≤ startPrice m := by
  obtain ⟨_,_,p⟩ := List.mem_filterMap.mp e
  exact emit_start p

def trimmedPart (n : ℤ) (L : List Offer) (i : Bool) := trim n (arcPart L i)

structure Geometry (n : ℤ) (L : List Offer) : Prop where
  forward : oneTurn left L
  backward : oneTurn right L
  shape : ∀ x ∈ L, Shape n x
  entries : ∀ i, (arcPart L i).IsChain (Entry n)

variable {n v : ℤ} {A B : Reading ℤ ℤ} {u : Bool} {k : ℕ}

theorem Geometry.ready (h : Geometry n (A.offers B u k)) (i : Bool) :
    Drawable n (trimmedPart n (A.offers B u k) i) :=
  drawable_trim (fun x e => h.shape x (part_mem e)) (fun _ e => offers_start (part_mem e))
    (h.entries i) (part_nested n h.forward h.backward i)

theorem Geometry.priced (h : Geometry n (A.offers B u k))
    (draw : ∀ i, let P := trimmedPart n (A.offers B u k) i
                 Drawable n P → bill n P ≤ 2*v+1) :
    PricedParts n v (A.offers B u k) := by
  refine ⟨h.forward,h.backward,fun i _ => ?_⟩
  exact (trim_bill fun x e => h.shape x (part_mem e)).trans (draw i (h.ready i))

end SquareFold.Alignment
