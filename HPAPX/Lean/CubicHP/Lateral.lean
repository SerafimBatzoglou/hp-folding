module

public import CubicHP.Inner

/-! A white lane paired laterally on one outer face is paired laterally
    on the other. The partner may change. -/
@[expose] public section
namespace CubicHP

namespace Fold
variable {w : Word} {f : Fold w} {n x y : Site}

def Lateral (f : Fold w) (x n : Site) := ∃ t, Across n t ∧ f.Paired x (x+t)

theorem Lateral.neg (h : f.Lateral x n) : f.Lateral x (-n) := by
  obtain ⟨t,a,b⟩ := h
  exact ⟨t,a.neg,b⟩

theorem Lateral.block (h : f.Lateral x n) (p : f.Paired x y) : y ≠ x+n ∧ y ≠ x + -n := by
  obtain ⟨t,a,b⟩ := h
  rw [p.unique b]
  exact ⟨fun e => a.ne (add_left_cancel e),fun e => a.opp (add_left_cancel e)⟩

theorem Two.pair (p : f.Two x n) (s : Syntax w) (c : f.Clean 3 x) :
    f.Paired x (x + -n) ∨ f.Lateral x n := by
  obtain ⟨i,_,rfl⟩ := p.1.occ
  obtain ⟨ti,j,b,tj⟩ := p.dimer s c
  rcases p.passage s c b tj.1 with ⟨e,_⟩|⟨t,a,e,_⟩
  · exact .inl ⟨i,j,ti,tj,b,rfl,e⟩
  · exact .inr ⟨t,a,i,j,ti,tj,b,rfl,e⟩

theorem Two.parallel_pair (p : f.Two x n) (s : Syntax w)
    (c : f.Clean 4 x) (h : f.Lateral x n) : f.Lateral (x + -n) (-n) := by
  rcases p.reverse.pair s (c.move (dir_neg p.1.unit)) with u|u
  · rw [neg_neg,neg_add_cancel_right] at u
    exact ((h.block u.flip).2 rfl).elim
  · exact u

theorem Width.inner_faces (h : f.Width x n 2) :
    f.Two (hop x n+n) n ∧ f.Two (inner x n) (-n) := by
  have a := h.first_double.reverse
  rw [neg_neg] at a
  exact ⟨a,h.second_double⟩

end Fold

theorem level_five {n : Site} (h : n ∈ dirs) (x : Site) :
    level (hop x n+n) % 2 ≠ level x % 2 := by
  have unit : ∀ v ∈ dirs, level v = 1 ∨ level v = -1 := by decide
  have a := unit n h
  simp only [hop,level,Prod.fst_add,Prod.snd_add] at a ⊢
  omega

theorem far_hop (x n : Site) : hop (acrossGate x n 2) (-n) = Fold.inner x n+n := by
  simp only [acrossGate,hop_back,Fold.inner]

namespace Spell
open Fold
variable {g m B : ℕ} {ss : List Strand} {f : Fold (word g m ss)} {x n : Site}

def White (f : Fold (word g m ss)) (x : Site) :=
  ∃ i, f.pos i = x ∧ i.val % 2 ≠ black ss

theorem outer_persist (h : Roles B ss) (p : f.Width x n 2)
    (c : f.Ready (50*B+116) x) (col : White f x) (left : f.Lateral (hop x n) n) :
    f.Lateral (hop (acrossGate x n 2) (-n)) (-n) := by
  have s := syntax_word g m ss
  have unit := p.start.1.unit
  have a : f.Ready (50*B+112) (hop x n) := c.near (hop_step unit)
  have b : f.Ready (50*B+111) (hop x n+n) := a.move unit
  have first := p.first_double.parallel_pair s a.clean.weaken left.neg
  rw [neg_neg] at first
  obtain ⟨t,tr,bond⟩ := first
  obtain ⟨i,xi,wi⟩ := col
  obtain ⟨k,_,ek⟩ := p.inner_faces.1.1.occ
  have ne : k.val % 2 ≠ i.val % 2 := by
    rw [ne_eq,← f.parity,xi,ek]
    exact level_five unit x
  have black_k : k.val % 2 = black ss := by have := black_bound ss; omega
  have ins : Inside f (hop x n+n) n := ⟨p.inner_faces.1.1,p.second_double⟩
  have last : f.Lateral (inner x n) n := inner_propagate h bond tr ins b ek black_k
  have d : f.Ready 4 (inner x n) := b.near (hop_step unit)
  have out := p.second_double.parallel_pair s d.clean last.neg
  rw [neg_neg] at out
  rw [far_hop]
  exact out.neg

end Spell
end CubicHP
