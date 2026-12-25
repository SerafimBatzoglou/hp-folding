module
public import Ratio.CheckMove

/-! Small checked chunks of literal data assembled into a balanced tree.
Only the values returned by lookup matter, not the construction of a chunk. -/
@[expose] public section
namespace Ratio.Pack

abbrev Row := ℕ → ℕ

def field (z start width : ℕ) := Nat.land (Nat.shiftRight z start) (2^width - 1)
def packed (w z : ℕ) : Row := fun i => field z (i*w) w
def join (n : ℕ) (a b : Row) : Row := fun i => if i < n then a i else b (i-n)

def Valid (test : ℕ → Bool) (f : Row) (n : ℕ) : Prop :=
  ∀ i, i < n → test (f i) = true

def batch (test : ℕ → Bool) (f : Row) (n : ℕ) : Bool := (List.range n).all (fun i => test (f i))

section
variable {test : ℕ → Bool} {a b : Row} {m n : ℕ}

theorem valid (h : batch test a n = true) : Valid test a n :=
  fun _ hi => List.all_eq_true.mp h _ (List.mem_range.mpr hi)

theorem Valid.joined (u : Valid test a m) (v : Valid test b n) :
    Valid test (join m a b) (m+n) := by
  intro i h
  unfold join
  split
  · exact u i (by omega)
  · exact v _ (by omega)

end

def xy (c : ℕ) : Site := ((field c 3 3 : ℤ)-3,(field c 0 3 : ℤ)-3)
def kind (c : ℕ) : Flag := if c = 0 then .zero else if c = 1 then .short else .long

def terrain (o : ℕ) (hs : Finset Site) : Window :=
  let r : ℤ := field o 0 2
  ⟨r,fun p => Nat.testBit o ((p.1 + 2 - r)*5+p.2+4).toNat,hs⟩

namespace Space

def src (z : ℕ) := field z 0 17
def dst (z : ℕ) := field z 17 17
def tag (z : ℕ) := field z 34 2
def disp (z : ℕ) := field z 36 6
def action (z : ℕ) : Move :=
  ⟨xy (disp z),xy (field z 42 6),xy (field z 48 6),
   if field z 54 1 = 1 then (0,1) else (0,-1)⟩

def test (z : ℕ) : Bool :=
  let s := terrain (src z) ∅
  let t := terrain (dst z) ∅
  let m := action z
  let k := kind (tag z)
  m.testShape k && disjoint [Beam.point m.q] (m.rays k) &&
    s.preserves t m.q && (m.allSites k).all (s.testBeam t m.q)

theorem safe {z : ℕ} (h : test z) (s t : Finset Site)
    (known : ∀ x ∈ t, x = 0 ∨ xy (disp z) + x ∈ s)
    (credit : ℕ) (pay : credit + debit (kind (tag z)) ≤ hits s (xy (disp z))) :
    (terrain (src z) s).frame.Step (terrain (dst z) t).frame
      (kind (tag z)) (action z) credit :=
  Window.test_ok (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h,decide_eq_true known⟩,
    decide_eq_true pay⟩)

end Space
end Ratio.Pack
