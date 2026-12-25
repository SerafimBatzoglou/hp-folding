module

public import SquareFold.RowRange

/-! A layered directed graph with deterministic maximization.
Zero denotes unreachable. Every attainable value has a one-unit offset. -/
@[expose] public section
namespace SquareFold.Sweep

def arg (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => let a := arg f k; if f a < f k then k else a

theorem arg_lt (f : ℕ → ℕ) {n : ℕ} (p : 0 < n) : arg f n < n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [arg]
    | succ j =>
      have := ih (by omega)
      rw [arg]
      split <;> omega

theorem arg_le (f : ℕ → ℕ) {n i : ℕ} (p : i < n) : f i ≤ f (arg f n) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rw [arg]
    by_cases b : i < k
    · have := ih b
      split <;> omega
    have := show i = k by omega
    subst i
    split <;> omega

structure Network where
  width : ℕ
  pos : 0 < width
  first : ℕ → Bool
  last : ℕ → Bool
  edge : ℕ → ℕ → Bool
  weight : ℕ → ℕ → ℕ

namespace Network
variable (g : Network)

def offer (v : ℕ → ℕ) (j i : ℕ) :=
  if 0 < v i ∧ g.edge i j then v i + g.weight i j else 0

def update (v : ℕ → ℕ) (j : ℕ) :=
  g.offer v j (arg (g.offer v j) g.width)

def value : ℕ → ℕ → ℕ
  | 0 => fun i => if g.first i then 1 else 0
  | h+1 => g.update (value h)

def parent (h j : ℕ) := arg (g.offer (g.value h) j) g.width

def path : ℕ → ℕ → ℕ → ℕ
  | 0,j,_ => j
  | h+1,j,y => if y ≤ h then path h (g.parent h j) y else j

def reward (h : ℕ) (z : ℕ → ℕ) := ∑ y ∈ Finset.range h, g.weight (z y) (z (y+1))

structure Valid (h : ℕ) (z : ℕ → ℕ) : Prop where
  bounded : ∀ y, y ≤ h → z y < g.width
  start : g.first (z 0)
  connected : ∀ y, y < h → g.edge (z y) (z (y+1))

def finalValue (h j : ℕ) := if g.last j then g.value h j else 0
def winner (h : ℕ) := arg (g.finalValue h) g.width
def solve (h : ℕ) := g.path h (g.winner h)

variable {g} {h j : ℕ} {z : ℕ → ℕ}

theorem Valid.upper (a : g.Valid h z) : g.reward h z + 1 ≤ g.value h (z h) := by
  induction h with
  | zero => simp [value,a.start,reward]
  | succ h ih =>
    have u : g.Valid h z :=
      ⟨fun y b => a.bounded y (by omega),a.start,fun y b => a.connected y (by omega)⟩
    have l := ih u
    rw [value,update]
    refine le_trans ?_ (arg_le _ (a.bounded h (by omega)))
    rw [offer,ite_eq_left (And.intro (by omega) (a.connected h (by omega)))]
    rw [reward,Finset.sum_range_succ]
    unfold reward at l
    omega

theorem path_last (g : Network) (h j : ℕ) : g.path h j h = j := by
  cases h <;> simp [path]

theorem realizes (b : j < g.width) (a : 0 < g.value h j) :
    g.Valid h (g.path h j) ∧ g.reward h (g.path h j)+1 = g.value h j := by
  induction h generalizing j with
  | zero =>
    have s : g.first j = true := by cases t : g.first j <;> simp [value,t] at *
    exact ⟨⟨fun _ _ => b,s,by simp⟩,by simp [reward,value,s]⟩
  | succ h ih =>
    let i := g.parent h j
    have eq : g.value (h+1) j = g.offer (g.value h) j i := rfl
    have ok : 0 < g.value h i ∧ g.edge i j = true := by
      by_contra bad
      rw [eq,offer,ite_eq_right bad] at a
      omega
    have ii : i < g.width := arg_lt _ g.pos
    obtain ⟨v,e⟩ := ih ii ok.1
    have old (y : ℕ) (l : y ≤ h) : g.path (h+1) j y = g.path h i y :=
      by rw [path,ite_eq_left l]
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro y l
      by_cases c : y ≤ h
      · rw [old y c]
        exact v.bounded _ c
      rw [show y = h+1 by omega,path_last]
      exact b
    · rw [old 0 (by omega)]
      exact v.start
    · intro y l
      rw [old y (by omega)]
      by_cases c : y < h
      · rw [old (y+1) c]
        exact v.connected _ c
      rw [show y = h by omega,path_last,path_last]
      exact ok.2
    have same : g.reward h (g.path (h+1) j) = g.reward h (g.path h i) := by
      apply Finset.sum_congr rfl
      intro y mem
      have c := Finset.mem_range.mp mem
      rw [old y c.le,old (y+1) c]
    rw [reward,Finset.sum_range_succ,old h le_rfl,path_last,path_last,
      eq,offer,ite_eq_left ok]
    unfold reward at same e
    omega

theorem optimal (a : g.Valid h z) (t : g.last (z h)) :
    g.Valid h (g.solve h) ∧ g.last (g.solve h h) ∧ g.reward h z ≤ g.reward h (g.solve h) := by
  have u := a.upper
  have b : g.value h (z h) ≤ g.finalValue h (g.winner h) := by
    have r := arg_le (g.finalValue h) (a.bounded h le_rfl)
    rwa [show g.finalValue h (z h) = g.value h (z h) from ite_eq_left t] at r
  have l : g.last (g.winner h) = true := by
    by_contra no
    rw [finalValue,ite_eq_right no] at b
    omega
  rw [finalValue,ite_eq_left l] at b
  obtain ⟨v,e⟩ := realizes (g := g) (j := g.winner h) (h := h) (arg_lt _ g.pos) (by omega)
  exact ⟨v,by rw [solve,path_last]; exact l,by unfold solve; omega⟩

end Network
end SquareFold.Sweep
