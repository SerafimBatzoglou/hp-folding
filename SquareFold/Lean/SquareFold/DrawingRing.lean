module

public import SquareFold.DrawingClaims

/-! Marked height-two excursions. The two bits in an option
record the same-arm contact and the availability of the site on
the middle row for a cross contact. -/
@[expose] public section
namespace SquareFold.Drawing
open SquareHP Rung

abbrev Choice := ℕ × ℤ × ℤ

structure Ring (d : ℤ) (A : ℤ → Prop) (F : Prop) (p : Choice) where
  arm : Arm d 2 F (p.1=1)
  ray : p.1 ≤ 1
  u : ℤ
  lo : 0 < u
  hi : u < d
  atMid : arm.path u = (0,1)
  mid : Bit p.2.2 (A u)
  i : ℤ
  j : ℤ
  l : 0 ≤ i
  h : j ≤ d
  ord : i ≤ j
  bonus : Bit p.2.1 (Local d A arm.path i j)

variable {d : ℤ} {A : ℤ → Prop} {F : Prop} {s : Replay.Ends}

def direct (a : Marked s d A) (q : d=2) (F : Prop) : Ring d A F (1,0,s.mid) where
  arm := excursion (a := 0) (k := 0) (by decide) (by decide) (by decide)
    (by omega) (by intros; omega) (by intros; omega)
  ray := le_rfl
  u := 1
  lo := by decide
  hi := by omega
  atMid := rfl
  mid := a.mid.map And.right
  i := 0
  j := 0
  l := le_rfl
  h := by omega
  ord := le_rfl
  bonus := Or.inl rfl

def upperLoop (a : Marked s d A) (q : 4 ≤ d) (F : Prop) :
    Ring d A F (0,s.front,s.front) where
  arm := excursion (a := (d-2)/2) (k := 1) (by omega) (by decide) (by decide)
    (by have := a.ev; omega) (by intros; omega) (by simp)
  ray := Nat.zero_le _
  u := 1
  lo := by decide
  hi := by omega
  atMid := rfl
  mid := a.front.map And.right
  i := 1
  j := d
  l := by decide
  h := le_rfl
  ord := by omega
  bonus := by
    refine a.front.map fun b => ⟨by decide,le_rfl,by omega,b.2,a.finish,?_⟩
    change Adj (0,1) (rise ((d-2)/2) 1 d)
    have := a.ev
    rw [rise,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
      Fan.adj_iff]
    omega

def lowerLoop (a : Marked s d A) (q : 4 ≤ d) (use : F) :
    Ring d A F (1,s.back,s.back) where
  arm := excursion (a := (d-2)/2) (k := 0) (by omega) (by decide) (by decide)
    (by have := a.ev; omega) (fun _ _ => use) (by intros; decide)
  ray := le_rfl
  u := d-1
  lo := by omega
  hi := by omega
  atMid := by
    change rise ((d-2)/2) 0 (d-1) = _
    have := a.ev
    rw [rise,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
    exact Prod.ext (by dsimp only; omega) rfl
  mid := a.back.map And.right
  i := 0
  j := d-1
  l := le_rfl
  h := by omega
  ord := by omega
  bonus := by
    refine a.back.map fun b => ⟨le_rfl,by omega,by omega,a.start,b.2,?_⟩
    change Adj (0,0) (rise ((d-2)/2) 0 (d-1))
    have := a.ev
    rw [rise,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
      Fan.adj_iff]
    omega

theorem ring_of_mem {b : Bool} {p : Choice} (a : Marked s d A)
    (free : b = true → F) (allowed : p ∈ Replay.loops s b) : Nonempty (Ring d A F p) := by
  rw [Replay.loops] at allowed
  split at allowed
  · obtain rfl := List.mem_singleton.mp allowed
    exact ⟨direct a (a.short.mp ‹_›) F⟩
  have q : 4 ≤ d := by
    have : d ≠ 2 := mt a.short.mpr ‹_›
    have := a.len
    have := a.ev
    omega
  rcases List.mem_append.mp allowed with h|h
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨upperLoop a q F⟩
  split at h
  · obtain rfl := List.mem_singleton.mp h
    exact ⟨lowerLoop a q (free ‹_›)⟩
  simp at h

end SquareFold.Drawing
