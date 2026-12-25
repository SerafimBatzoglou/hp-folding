module

public import FccHP.TwoSides

/-! The compiler-facing data for SEVEN Section 5. A triple names
the three word visits and the single visit across the boundary.
The selection of a donor and the payment relation are conclusions. -/
@[expose] public section
namespace FccHP.Seven

structure Triple (w : Word) where
  one : Idx w
  two : Idx w
  three : Idx w
  other : Idx w

abbrev Tests (w : Word) (bits : ℕ) := Fin bits → Test → Triple w

end FccHP.Seven

namespace FccHP.Fold
open Seven

def Pays {w : Word} {q k M bits : ℕ}
    (f : Fold w) (L : Alphabet q k M) (tag : ℕ → Tag q)
    (borrow give : Tests w bits) (z : Fin bits) (t : Test) :=
  let b := borrow z t
  let d := give z t
  f.Exchange L (tag (cut z t)) (tag (cut z t+1)).flip b.one b.two b.three d.one d.two d.three

structure Schedule {w : Word} {q k M bits : ℕ} {O : Type}
    (f : Fold w) (L : Alphabet q k M) (tag : ℕ → Tag q) (origin : Idx w)
    (a c : Bits bits) (label : O → Outer bits)
    (S : ℕ → Idx w → Prop) (F : O → ℕ → Idx w → Prop)
    (borrow : Tests w bits) (give : O → Tests w bits) : Prop where
  central : L.Strand tag (108*bits) S
  start : S 0 origin
  outer : ∀ x, L.Strand tag (108*bits) (F x)
  separate : ∀ x, Apart (108*bits) S (F x)
  diff : ∀ x y, x ≠ y → Apart (108*bits) (F x) (F y)
  request : ∀ z t, ask (a z) (c z) t →
    let b := borrow z t
    let s := cut z t
    S s b.other ∧ S (s+1) b.one ∧ S (s+1) b.two ∧
      L.Opening tag (108*bits) s b.other b.one b.two b.three
  roles : ∀ z t, ask (a z) (c z) t →
    f.DonorsAt L tag (108*bits) (cut z t) origin (borrow z t).other
      (fun D E J K => ∃ x, (label x).offers z t ∧ give x z t = ⟨D,E,J,K⟩ ∧ F x (cut z t) D)

end FccHP.Fold
