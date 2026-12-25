module

public import FccHP.RotationSeed

/-! Compute a zig-zag lift from exactly two old rotation reads. The order of returned ports follows the two shifts. -/
@[expose] public section
namespace FccHP.Rotation
open Port (endpoint Fast)
open Expander (Seed Powers)
open Access Series NPComplete.CookLevin
open Scan (cell flag)
open Iterate (System Number)
open Format (Data unaries)
variable {N D m n t i j q : ℕ} {S : Type} {C : Context S} {k b : ℕ} {V : Type} [DecidableEq V]

def grow (H : Seed q) (a : Data) (x d : ℕ) : Pair :=
  let y := seed H (x % (q^8)) (d / (q*q))
  let l := lookup (q^4) a (x / (q^8)) (y.1 / (q^4))
  let r := lookup (q^4) a l.1 (y.1 % (q^4))
  let z := seed H (r.2 + q^4*l.2) (d % (q*q))
  (z.1 + q^8*r.1,z.2 + q*q*y.2)

theorem grow_eq (N : ℕ) (H : Seed q) (G : Map n (q^4)) (p : Fin (n*q^8) × Fin (q^4)) :
    grow H (table N G) p.1.val p.2.val = nat (Expander.grow H G p) := by
  let u := finProdFinEquiv.symm p.1
  let v := (Expander.pair q).symm p.2
  let y := H (u.2,v.1)
  let b := (Expander.both q).symm y.1
  let l := G (u.1,b.1)
  let r := G (l.1,b.2)
  let t := Expander.both q (l.2,r.2)
  have h : seed H (p.1.val % (q^8)) (p.2.val / (q*q)) = nat y := seed_eq H (u.2,v.1)
  have e : lookup (q^4) (table N G) (p.1.val / (q^8)) ((nat y).1 / (q^4)) = nat l :=
    lookup_eq N G (u.1,b.1)
  have f : lookup (q^4) (table N G) (nat l).1 ((nat y).1 % (q^4)) = nat r :=
    lookup_eq N G (l.1,b.2)
  have g : seed H ((nat r).2 + q^4*(nat l).2) (p.2.val % (q*q)) = nat (H (t,v.2)) :=
    seed_eq H (t,v.2)
  unfold grow
  dsimp only
  rw [h,e,f,g]
  rfl

end FccHP.Rotation
