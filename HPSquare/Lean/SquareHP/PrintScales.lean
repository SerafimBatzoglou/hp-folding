module

public import SquareHP.PrintIntegers

/-! Integer scales, including the signed linear and quadratic list codes. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Rails
variable {U R : Type} {k : U → R} {x : U → Tape}

namespace Measured
variable {i j l r : U → ℕ} {s : U → Size} (d : Measured k x s)
include d

theorem mass : Signed k x (fun u => (s u).ordinaryMass) :=
  (Signed.ofN d.largest).mul (Signed.const k x 118)

theorem scale : Signed k x (fun u => (s u).scaleW) :=
  ((Signed.const k x 10000).mul d.mass).mul
    (((Signed.ofN d.groups).add (Signed.const k x 1)).pow 2)

theorem w : Count k x (fun u => (s u).wNat) := d.scale.pos

theorem K : Signed k x (fun u => (s u).K) :=
  (Signed.const k x (10^40)).mul (((Signed.ofN d.m).add (Signed.const k x 1)).pow 20)

theorem unit : Signed k x (fun u => (s u).unitZ) :=
  ((Signed.const k x 100).mul (d.K.pow 2)).mul (Signed.ofN d.w)

theorem eta : Signed k x (fun u => (s u).etaZ) :=
  ((Signed.const k x (10^67)).mul (((Signed.ofN d.m).add (Signed.const k x 1)).pow 34)).mul
    (Signed.ofN d.w)

theorem lambda : Signed k x (fun u => (s u).lambdaZ) :=
  (Signed.const k x 10).mul d.eta

theorem tau : Signed k x (fun u => (s u).tauZ) :=
  (Signed.const k x 100).mul d.lambda

theorem J : Signed k x (fun u => (s u).J) :=
  (Signed.const k x (10^5)).mul
    ((((Signed.ofN d.m).add (Signed.const k x 1)).pow 2).mul (d.tau.pow 2))

omit d in
theorem signed (a : Count k x j) (b : Count k x i) :
    Signed k x (fun u => signedCode (j u) (i u)) :=
  let c := Count.const k x
  let t := (Signed.ofN a).add (Signed.const k x 1)
  Signed.choose (b.eq (c 0)) t (Signed.choose (b.eq (c 1)) t.minus
    (Signed.choose (b.eq (c 2)) (t.pow 2) (t.pow 2).minus))

theorem V (a : Count k x j) (b : Count k x i) :
    Signed k x (fun u => (s u).V (j u) (i u)) :=
  d.scale.quarter.add (((Signed.const k x 10).mul d.mass).mul (signed a b))

theorem codeLength (t : Count k x r) (a : Count k x j) (b : Count k x i) :
    Count k x (fun u => (s u).codeLength (r u) (j u) (i u)) :=
  let c := Count.const k x
  let v := (d.V a b).pos
  pickN (t.eq (c 2)) v (pickN (eitherT (t.eq (c 1)) (t.eq (c 3)))
    ((v.pow 2).sub v) ((c 3).mul v))

theorem pitch (a : Count k x l) : Count k x (fun u => (s u).pitch (l u)) :=
  pickN (a.eq (Count.const k x 10)) (Count.const k x 3) d.mobile

theorem countF (a : Count k x l) : Count k x (fun u => (s u).countF (l u)) :=
  pickN (a.eq (Count.const k x 10)) d.groups (Count.const k x 4)

end Measured
end SquareHP.Binary.IO
