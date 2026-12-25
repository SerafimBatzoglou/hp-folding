module

public import HP3D.WindowBook

/-! Exact column numbers of the fixed masks in each of the two scans. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

open Scene Lower.Patch
namespace Mask
open Expr

set_option Elab.async false

variable (L : Limit) (i : Bool)

theorem m0 : freq L.rate i missed = counts L i 0 :=
  identifies (k := 0) (t := missed) rfl (by decide) L i

theorem m1 : freq L.rate i reserved = counts L i 1 :=
  identifies (k := 1) (t := reserved) rfl (by decide) L i

theorem m2 : freq L.rate i doubleD = counts L i 2 :=
  identifies (k := 2) (t := doubleD) rfl (by decide) L i

theorem m3 : freq L.rate i doubleM = counts L i 3 :=
  identifies (k := 3) (t := doubleM) rfl (by decide) L i

theorem m4 : freq L.rate i dLong = counts L i 4 :=
  identifies (k := 4) (t := dLong) rfl (by decide) L i

theorem m5 : freq L.rate i firstD = counts L i 5 :=
  identifies (k := 5) (t := firstD) rfl (by decide) L i

theorem m6 : freq L.rate i (lead true) = counts L i 6 :=
  identifies (k := 6) (t := (lead true)) rfl (by decide) L i

theorem m7 : freq L.rate i fresh = counts L i 7 :=
  identifies (k := 7) (t := fresh) rfl (by decide) L i

theorem m8 : freq L.rate i wall = counts L i 8 :=
  identifies (k := 8) (t := wall) rfl (by decide) L i

theorem m9 : freq L.rate i emptyTwo = counts L i 9 :=
  identifies (k := 9) (t := emptyTwo) rfl (by decide) L i

theorem m10 : freq L.rate i Terminal.exactlyTwo = counts L i 10 :=
  identifies (k := 10) (t := Terminal.exactlyTwo) rfl (by decide) L i

theorem m12 : freq L.rate i Trade.three = counts L i 12 :=
  identifies (k := 12) (t := Trade.three) rfl (by decide) L i

theorem m15 : freq L.rate i (donorMask false) = counts L i 15 :=
  identifies (k := 15) (t := (donorMask false)) (by change (back (give false)).input = _; rw [input,give_read]; rfl) (by decide) L i

theorem m16 : freq L.rate i (donorMask true) = counts L i 16 :=
  identifies (k := 16) (t := (donorMask true)) (by change (step (give true)).input = _; rw [input,give_read]; rfl) (by decide) L i

theorem m17 : freq L.rate i Scene.empty = counts L i 17 :=
  identifies (k := 17) (t := Scene.empty) rfl (by decide) L i

theorem m18 : freq L.rate i Release.longStart = counts L i 18 :=
  identifies (k := 18) (t := Release.longStart) rfl (by decide) L i

theorem m19 : freq L.rate i Release.safePos = counts L i 19 :=
  identifies (k := 19) (t := Release.safePos) rfl (by decide) L i

theorem m20 : freq L.rate i Trade.four = counts L i 20 :=
  identifies (k := 20) (t := Trade.four) rfl (by decide) L i

theorem m27 : freq L.rate i Run.middle = counts L i 27 :=
  identifies (k := 27) (t := Run.middle) rfl (by decide) L i

theorem m28 : freq L.rate i Run.starting = counts L i 28 :=
  identifies (k := 28) (t := Run.starting) rfl (by decide) L i

theorem m29 : freq L.rate i Run.trailing = counts L i 29 :=
  identifies (k := 29) (t := Run.trailing) rfl (by decide) L i

theorem m30 : freq L.rate i Run.third = counts L i 30 :=
  identifies (k := 30) (t := Run.third) rfl (by decide) L i

theorem m31 : freq L.rate i Run.second = counts L i 31 :=
  identifies (k := 31) (t := Run.second) rfl (by decide) L i

theorem m32 : freq L.rate i Run.either = counts L i 32 :=
  identifies (k := 32) (t := Run.either) rfl (by decide) L i

theorem m33 : freq L.rate i Run.more = counts L i 33 :=
  identifies (k := 33) (t := Run.more) rfl (by decide) L i

theorem m36 : freq L.rate i Terminal.n₁ = counts L i 36 :=
  identifies (k := 36) (t := Terminal.n₁) rfl (by decide) L i

theorem m37 : freq L.rate i Terminal.nL = counts L i 37 :=
  identifies (k := 37) (t := Terminal.nL) rfl (by decide) L i

theorem m38 : freq L.rate i Exchange.last = counts L i 38 :=
  identifies (k := 38) (t := Exchange.last) rfl (by decide) L i

theorem m39 : freq L.rate i Exchange.checked = counts L i 39 :=
  identifies (k := 39) (t := Exchange.checked) rfl (by decide) L i

theorem m40 : freq L.rate i Terminal.finalSlot = counts L i 40 :=
  identifies (k := 40) (t := Terminal.finalSlot) rfl (by decide) L i

theorem m41 : freq L.rate i Terminal.bothSafe = counts L i 41 :=
  identifies (k := 41) (t := Terminal.bothSafe) rfl (by decide) L i

theorem m42 : freq L.rate i Exchange.one = counts L i 42 :=
  identifies (k := 42) (t := Exchange.one) rfl (by decide) L i

theorem m43 : freq L.rate i Exchange.afterD = counts L i 43 :=
  identifies (k := 43) (t := Exchange.afterD) rfl (by decide) L i

theorem m44 : freq L.rate i Exchange.clear = counts L i 44 :=
  identifies (k := 44) (t := Exchange.clear) rfl (by decide) L i

theorem m45 : freq L.rate i Trade.fourM = counts L i 45 :=
  identifies (k := 45) (t := Trade.fourM) rfl (by decide) L i

theorem m62 : freq L.rate i Isolated.watch = counts L i 62 :=
  identifies (k := 62) (t := Isolated.watch) rfl (by decide) L i

theorem m287 : freq L.rate i Bypass.twoFree = counts L i 287 :=
  identifies (k := 287) (t := Bypass.twoFree) rfl (by decide) L i

theorem m286 : freq L.rate i Exchange.clear = counts L i 286 :=
  identifies (k := 286) (t := Exchange.clear) rfl (by decide) L i

end Mask
end Local
end
end HP3D.Profile
