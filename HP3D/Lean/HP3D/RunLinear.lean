module

public import HP3D.RunColumns
public import HP3D.DepthTable

/-! Sound integer comparison on every generator, using 1028 packed lanes. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


def Field.vector : Field → Wide.Block
  | .one => ⟨oneData,200000⟩
  | .gap => ⟨gapData,200000⟩
  | .group => ⟨groupData,200000⟩
  | .request => ⟨requestData,200000⟩
  | .active => ⟨activeData,200000⟩
  | .fourth => ⟨fourthData,200000⟩
  | .col => ⟨colData,200000⟩
  | .lost => ⟨lostData,200000⟩
  | .cuts => ⟨cutsData,200000⟩
  | .special => ⟨specialData,200000⟩
  | .short => ⟨shortData,200000⟩
  | .strip => ⟨stripData,200000⟩
  | .variableDepth j => ⟨Depth.table (j%12),800000000⟩

theorem Field.vector_ok (f : Field) :
    Wide.Represents 127 1028 f.vector (fun m => f.lane m) := by
  cases f with
  | one => exact one_spec
  | gap => exact gap_spec
  | group => exact group_spec
  | request => exact request_spec
  | active => exact active_spec
  | fourth => exact fourth_spec
  | col => exact col_spec
  | lost => exact lost_spec
  | cuts => exact cuts_spec
  | special => exact special_spec
  | short => exact short_spec
  | strip => exact strip_spec
  | variableDepth j =>
    simp only [depth_lane]
    exact Depth.table_spec _ (Nat.mod_lt _ (by decide))

inductive Formula where
  | field (x : Field)
  | plus (p q : Formula)
  | minus (p q : Formula)
  | times (c : ℤ) (p : Formula)

namespace Formula

instance : Add Formula := ⟨plus⟩
instance : Sub Formula := ⟨minus⟩
instance : SMul ℤ Formula := ⟨times⟩

def bundle : Formula → Wide.Block
  | .field f => f.vector
  | .plus p q => p.bundle.plus q.bundle
  | .minus p q => p.bundle.minus q.bundle
  | .times c p => p.bundle.times c

def eval (x : Field → ℕ) : Formula → ℤ
  | .field f => x f
  | .plus p q => eval x p + eval x q
  | .minus p q => eval x p - eval x q
  | .times c p => c * eval x p

def run (p : Formula) (m : ℕ) := eval (fun f => f.value m) p

noncomputable def price (p : Formula) : Price := fun i => p.run (z i)

def ok (p : Formula) := p.bundle.check 127 1028

theorem correct (p : Formula) :
    Wide.Represents 127 1028 p.bundle (fun m => eval (fun f => f.lane m) p) := by
  induction p with
  | field f => exact f.vector_ok
  | plus p q a b => exact a.plus b
  | minus p q a b => exact a.minus b
  | times c p a => exact a.times c

theorem stable (p : Formula) (m : ℕ) (h : 1024 ≤ m) :
    p.run (m+3) = p.run m + eval Field.slope p := by
  unfold run
  induction p with
  | field f => simp [eval,Field.increment _ m h]
  | plus p q a b => simp only [eval,a,b]; ring
  | minus p q a b => simp only [eval,a,b]; ring
  | times c p a => simp only [eval,a]; ring

theorem checked {p : Formula} (v : p.ok = true) (m : ℕ) : 0 ≤ p.run m := by
  have u := (correct p).result v
  apply periodic p.run _ (stable p) _ _ m
  · simpa only [Field.lane,ite_true] using u 1027 (by decide)
  intro i h
  simpa only [Field.lane,ite_eq_right (show i ≠ 1027 by omega),run] using u i (by omega)

theorem result {p : Formula} (v : p.ok = true) (i : Gen) : 0 ≤ p.price i :=
  by unfold price; exact_mod_cast checked v (z i)

theorem add_price (p q : Formula) (i : Gen) :
    price (p+q) i = price p i + price q i := Int.cast_add ..

theorem sub_price (p q : Formula) (i : Gen) :
    price (p-q) i = price p i - price q i := Int.cast_sub ..

theorem mul_price (c : ℤ) (p : Formula) (i : Gen) :
    price (c • p) i = c * price p i := Int.cast_mul ..

end Formula
end HP3D.Profile.Runs
