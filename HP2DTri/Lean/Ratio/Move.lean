module
public import Ratio.Earn

/-! A move reserves the union of the routes for all permitted gap lengths.
Only the H displacement q is used for contact scoring. -/
@[expose] public section
namespace Ratio
open Letter

structure Move where
  q : Site
  a : Site
  b : Site
  d : Site

namespace Move
variable (m : Move)

def area (k : Flag) (x : Site) : Prop :=
  match k with
  | .zero => False
  | .short => x = m.a
  | .long => reserve m.a m.b m.d x

def used (k : Flag) (x : Site) := x = m.q ∨ m.area k x

def Shape (k : Flag) : Prop :=
  match k with
  | .zero => Adj 0 m.q
  | .short => Adj 0 m.a ∧ Adj m.a m.q
  | .long => Adj 0 m.a ∧ Adj m.a m.b ∧ Adj m.b m.q ∧ m.d ∈ dirs

structure Legal (k : Flag) : Prop where
  valid : m.Shape k
  clear : ¬m.area k m.q

def ps : ℕ → List Site
  | 0 => []
  | 1 => [m.a]
  | n+2 => route m.a m.b m.d n

def sites (n : ℕ) := m.ps n ++ [m.q]

theorem segment (n : ℕ) (h : m.Legal (flag n)) :
    (m.ps n).length = n ∧ (m.sites n).Nodup ∧ (0 :: m.sites n).IsChain Adj ∧
      ∀ x ∈ m.sites n, m.used (flag n) x := by
  obtain ⟨ok,c⟩ := h
  match n with
  | 0 =>
    have a : Adj 0 m.q := ok
    simp [ps,sites,used,a]
  | 1 =>
    have a : Adj 0 m.a ∧ Adj m.a m.q := ok
    simp [ps,sites,used,area,flag,a.1,a.2,a.2.ne]
  | n+2 =>
    have a : Adj 0 m.a ∧ Adj m.a m.b ∧ Adj m.b m.q ∧ m.d ∈ dirs := ok
    obtain ⟨strand,inside⟩ := route_spec a.2.1 a.2.2.2 n
    have full := strand.snoc a.2.2.1 (fun mem => c (inside _ mem))
    refine ⟨strand.size,full.simple,full.walk.cons ?_,?_⟩
    · simp [full.first,a.1]
    · intro x mem
      rcases List.mem_append.mp mem with left|right
      · exact Or.inr (inside x left)
      · exact Or.inl (List.mem_singleton.mp right)

def render (p : Site) (n : ℕ) := (m.sites n).map (p+·)

variable {m} {p : Site} {n : ℕ}

theorem Legal.place (h : m.Legal (flag n)) (p : Site) :
    Walk (polar n [H]) (m.render p n) ∧
    (p :: m.render p n).IsChain Adj ∧
    (m.render p n).getLast? = some (p+m.q) ∧
    paint (polar n [H]) (m.render p n) = {p+m.q} := by
  obtain ⟨len,nd,walk,_⟩ := m.segment n h
  have w : (p :: m.render p n).IsChain Adj := by
    have c : ((0 :: m.sites n).map (p+·)).IsChain Adj := by
      rw [List.isChain_map]
      apply walk.imp
      intro x y a
      simpa only [add_comm p x, add_comm p y] using a.shift p
    simpa [render] using c
  refine ⟨⟨?_,nd.map (add_right_injective p), (List.isChain_cons.mp w).2⟩,w,?_,?_⟩
  · simp [render,sites,len]
  · simp [render,sites]
  · rw [render,sites,List.map_append,paint_polar n (by simp [len])]
    simp [paint]

theorem Legal.used (h : m.Legal (flag n)) {y : Site} (memb : y ∈ m.render p n) :
    ∃ x, m.used (flag n) x ∧ y = p+x := by
  obtain ⟨x,mem,rfl⟩ := List.mem_map.mp memb
  exact ⟨x,(m.segment n h).2.2.2 x mem,rfl⟩

end Move
end Ratio
