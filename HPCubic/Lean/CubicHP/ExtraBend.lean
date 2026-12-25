module

public import CubicHP.TipShort

/-! The extra H at the outer corner of FOUR. At depth one the
outgoing arm is a translated returning arm with the corner and
anchor roles interchanged. -/
@[expose] public section
namespace CubicHP.Ratio.Single
open Weave

structure Spare (n : ℕ) (u v : ℕ → ℕ) (e : ℕ) : Prop extends Ordered n u v where
  oddTime : e%2 = 1
  beforeBend : u n+3 ≤ e
  afterBend : e+2 ≤ v n

def high (n e : ℕ) (v : ℕ → ℕ) := n + (v n-e+2)/4
def low (n e : ℕ) (v : ℕ → ℕ) := n + (v n-e+1)/4
def peak (n e : ℕ) (v : ℕ → ℕ) := e-1+2*(high n e v-n)
def bottom (n e : ℕ) (v : ℕ → ℕ) := extend (rear v) n (low n e v)

def wrist (n e : ℕ) (u : ℕ → ℕ) (i : ℕ) :=
  if i ≤ n then u i-2 else e-1+2*(i-(n+1))

def translate (p : Site) : Site := (X p,Y p-2,Z p)

def launch (n e : ℕ) (u v : ℕ → ℕ) (j : ℕ) : Site :=
  if j = 0 then (0,0,0)
  else if j < peak n e v then translate (climb true (wrist n e u) (high n e v) (j-1))
  else anchor false (high n e v)

def land (n e : ℕ) (v : ℕ → ℕ) := climb true (extend (rear v) n) (low n e v)

def bonus (n e : ℕ) (u v : ℕ → ℕ) : Line := fun j =>
  if j ≤ peak n e v then launch n e u v j else land n e v (v 0-j)

variable {n i j e k z : ℕ} {u v : ℕ → ℕ} {p q : Site}

namespace Spare
variable (s : Spare n u v e)
include s

theorem reaches : n < high n e v ∧ n ≤ low n e v ∧
    (high n e v = low n e v ∨ high n e v = low n e v+1) := by
  have := s.afterBend
  unfold high low
  omega

theorem length : peak n e v + 1 + bottom n e v = v 0 := by
  have := s.afterBend
  have := s.beforeBend
  have := s.oddTime
  have := s.odd n le_rfl
  have := s.reverse (Nat.zero_le _) le_rfl
  rw [peak,high,bottom,low,extend_add,rear]
  omega

theorem advance : u n+3 ≤ e ∧ e < peak n e v := by
  have := s.beforeBend
  have := s.reaches.1
  unfold peak
  omega

theorem peak_before : peak n e v < v n := by
  have := s.afterBend
  have := s.beforeBend
  unfold peak high
  omega

theorem returnRun : Rhythm true (extend (rear v) n) (low n e v) :=
  s.backward.extend s.reaches.2.1

theorem startRun (a : u 0 = 2) : Rhythm true (wrist n e u) (high n e v) := by
  refine ⟨by simp [wrist,a],?_,?_⟩
  · intro k _
    unfold wrist
    split
    · have := s.out.even k (by assumption)
      omega
    have := s.oddTime
    omega
  intro i j l _
  unfold wrist
  split_ifs with x y y
  · have := s.out.strict _ _ l y
    have := s.out.mono (Nat.zero_le _) x
    omega
  · have := s.out.mono x le_rfl
    have := s.beforeBend
    omega
  all_goals omega

theorem wrist_last : wrist n e u (high n e v) + 2 = peak n e v := by
  have := s.reaches.1
  rw [wrist,ite_eq_right (by omega),peak]
  omega

end Spare

theorem translate_inj (h : translate p = translate q) : p = q := by
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨a,b,c⟩
  simpa [translate,X,Y,Z] using h

theorem translate_adj (h : Adj p q) : Adj (translate p) (translate q) := by
  have t : translate q - translate p = q-p := by
    rcases p with ⟨x,y,z⟩
    rcases q with ⟨a,b,c⟩
    simp [translate,X,Y,Z,Prod.mk_sub_mk]
  exact (show _ ∈ dirs by rw [t]; exact h)

theorem swap_corner (k z : ℕ) :
    translate (ray true false k z) = ray false true k z := by
  simp [translate,X,Y,Z,ray]

theorem swap_anchor (k z : ℕ) :
    translate (ray true true (k+1) z) = ray false false k z := by
  simp [translate,X,Y,Z,ray]

theorem translated {a : ℕ → ℕ} {m : ℕ} (r : Rhythm true a m) (h : j ≤ a m) :
    ∃ c k z, (c = false → k < m) ∧ 0 < z ∧
      translate (climb true a m j) = ray false c k z := by
  have low := r.low h (.inl rfl)
  have bound := (r.found h).1
  unfold climb climbAt at low ⊢
  split_ifs at low ⊢ with x
  · have g : 0 < level a m j := x.1.resolve_left (by decide)
    rw [ray_z] at low
    refine ⟨false,level a m j-1,j-previous a (level a m j),fun _ => by omega,?_,?_⟩
    · exact show 0 < j-previous a (level a m j) by omega
    · rw [← swap_anchor,Nat.sub_add_cancel g]
  · rw [ray_z] at low
    exact ⟨true,_,_,by simp,show 0 < a (level a m j)+1-j by omega,swap_corner _ _⟩

end CubicHP.Ratio.Single
