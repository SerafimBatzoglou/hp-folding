module

public import HP3D.StripFlexStream

/-! Kernel boundary tests for every record format and for a heterogeneous stream. -/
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

namespace Replay

def flags10 : Tape := ⟨10,0⟩

def record (k : ℕ) := k + 512*32768
def last := record 394
def pair := record 395 + 2^34
def cuts := record 396 + 4*2^34 + 5*2^39
def cross0 := record 350
def sample (u : ℕ) := record 0 + 2^25*(last + 2^34*(u + 2^49*(cuts + 2^66*cross0)))

def test (n u : ℕ) (v : ℕ) : Bool :=
  match stream flags10 false n u with
  | none => false
  | some b => Lane.check 20 9800 b.seed && decide (digit 20 b.pay 175=789232+200*v)

theorem accept :
    test 1 (record 0) 0 = true ∧ test 1 last 1 = true ∧
    test 1 pair 2 = true ∧ test 1 cuts 2 = true ∧
    test 1 cross0 21 = true ∧ test 5 (sample pair) 21 = true := by decide +kernel

theorem reject :
    (stream flags10 false 1 (record 397)).isNone = true ∧
    (stream flags10 false 1 (last+350*2^25)).isNone = true ∧
    (stream flags10 false 1 (cuts-2^39)).isNone = true ∧
    (stream ⟨9,0⟩ false 1 cross0).isNone = true ∧
    (stream flags10 false 5 (sample (record 395))).isNone = true ∧
    (stream flags10 false 5 (sample (pair+2^45))).isNone = true := by decide +kernel

end Replay

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
