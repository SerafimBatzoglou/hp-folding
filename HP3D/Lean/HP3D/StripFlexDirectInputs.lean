module

public import HP3D.StripFlexFast

/-! Decode the same bank inputs using the primitive natural number recursor. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

namespace Packed
open Burst.Lane HP3D.Wide

namespace Direct
open Fast

noncomputable def page {α : Type} (l : List α) (n : ℕ) : Option α :=
  Nat.rec (motive:=fun _ => List α → Option α) (fun a => a[Nat.mod n 16]?)
    (fun _ ih a => ih (a.drop 16)) (Nat.div n 16) l

noncomputable def inflate (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih u => Nat.lor (Nat.shiftLeft (Nat.mod (Nat.shiftRight u 14) 1048576)
      (Nat.mul 21 (Nat.mod u 16384))) (ih (Nat.shiftRight u 34))) n

def unpack (c : ℕ) : Lane.Frame :=
  ⟨c.testBit 3,c.testBit 2,c.testBit 1,c.testBit 0,⟨Nat.mod (Nat.shiftRight c 4) 32,Nat.mod (Nat.shiftRight c 9) 134217728⟩⟩

noncomputable def brief (c : ℕ) : Lane.Node :=
  ⟨unpack (Nat.shiftRight c 16),inflate (Nat.mod (Nat.shiftRight c 52) 16384) (Nat.shiftRight c 66)⟩

noncomputable def collect (bank : Bank) (b n : ℕ) : ℕ → Option (List Lane.Node) :=
  Nat.rec (motive:=fun _ => ℕ → Option (List Lane.Node)) (fun _ => some [])
    (fun _ ih u =>
      let j := Nat.mod (Nat.shiftRight u 12) 1048576
      bif Nat.ble (Nat.add j 1) b then
        match page (bank j) (Nat.mod u 4096) with
        | none => none
        | some i => (ih (Nat.shiftRight u 32)).map (brief i::·)
      else none) n


theorem page_eq {α : Type} (l : List α) (n : ℕ) : page l n = Pages.read l n := by
  unfold page Pages.read
  change Nat.rec (motive:=fun _ => List α → Option α) (fun a => a[n%16]?)
    (fun _ ih a => ih (a.drop 16)) (n/16) l = Pages.page (n%16) l (n/16)
  generalize n/16 = k
  induction k generalizing l with
  | zero => rfl
  | succ k ih => rw [Pages.page]; exact ih _

theorem inflate_eq (n u : ℕ) : inflate n u = Lane.Run.expand n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Lane.Run.expand,← ih]
    rfl

theorem brief_eq (c : ℕ) : brief c = summary c := by
  rw [brief,inflate_eq]
  rfl

theorem collect_eq (bank : Bank) (b n u : ℕ) : collect bank b n u = Pages.inputs bank b n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    let j := (u >>> 12)%1048576
    change (bif Nat.ble (j+1) b then
        match page (bank j) (u%4096) with
        | none => none
        | some i => (collect bank b n (u >>> 32)).map (brief i::·)
      else none) = _
    rw [Bool.cond_eq_ite,page_eq,Pages.inputs,Pages.fetch]
    by_cases e : j < b
    · rw [ite_eq_left (Nat.ble_eq.mpr e),ite_eq_left e]
      cases Pages.read (bank j) (u%4096) <;> simp only [ih,brief_eq,Option.map_none,Option.map_some]
    rw [ite_eq_right (mt Nat.ble_eq.mp e),ite_eq_right e]

end Direct

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
