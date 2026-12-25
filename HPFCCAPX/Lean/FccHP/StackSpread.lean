module

public import FccHP.SpareLine

/-! Mixed families of regular and unmatched strands satisfy the
routing theorem, regardless of the prescribed order. -/
@[expose] public section
namespace FccHP.Stack
open Route Seven Alphabet
variable {bits n p g d : ℕ} {pos : 0 < bits} {G : Grid} {I J : Finset Grid.Key}
  {B u v y : ℤ} {x : Site} {w w' : Word} {S : Strand w} {T : Strand w'}

variable {i j : ℕ}

def Placed (B : ℤ) (G : Grid) (n : ℕ) (i : ℕ) (I : Finset Grid.Key) (S : Strand w) :=
  Main B G n I S ∨ (I = ∅ ∧ Spare B i S)

namespace Placed
variable (a : Placed B G n i I S) (b : Placed B G n j J T)

include a in
theorem bounds {z : Site} (h : z ∈ S.walk.occupied) : ∃ x, cart x = z ∧ Room B x := by
  rcases a with m|⟨_,m⟩
  · obtain ⟨x,rfl,t,_⟩ := m.bounds h
    exact ⟨x,rfl,t⟩
  · exact m.room z h

include a in
theorem signs (zero : G.atX 0 = 0) (pos : 0 < n) :
    S.start.1 ≤ 0 ∧ 0 < S.finish.1 := by
  rcases a with m|⟨_,m⟩
  · obtain ⟨_,_,d,l,r,s,t⟩ := m.ends
    rw [s,t]
    simp only [Grid.start,Grid.finish]
    rw [← zero]
    exact ⟨G.increasing.monotone (by omega),G.increasing (by omega)⟩
  · rw [m.sy,m.fy]
    have := m.long
    dsimp
    omega

include a b in
theorem disjoint (big : 0 < B) (ne : i ≠ j) (sep : Disjoint I J) :
    Disjoint S.walk.occupied T.walk.occupied := by
  apply Finset.disjoint_left.mpr
  intro y l r
  obtain ⟨x,rfl,_⟩ := a.bounds l
  rcases a with s|⟨_,s⟩ <;> rcases b with t|⟨_,t⟩
  · rw [s.occupied] at l
    rw [t.occupied] at r
    exact Finset.disjoint_left.mp (G.tiles_disjoint sep) l r
  · have := (s.bounded x l).2; have := t.shape _ r; omega
  · have := s.shape _ l; have := (t.bounded x r).2; omega
  · have := s.shape _ l; have := t.shape _ r; omega

include a b in
theorem low (big : 0 < B) (h : cart x ∈ T.walk.occupied) (e : x.2 = S.start.2) :
    S.start.1 ≤ x.1 := by
  have eq := congrArg Prod.fst e
  rcases a with s|⟨_,s⟩ <;> rcases b with t|⟨_,t⟩
  · exact s.low t h e
  · have := (s.bounded _ S.start_mem).2; have := t.shape _ h; omega
  · rw [s.sy] at eq; dsimp at eq; have := (t.bounded x h).2; omega
  · rw [s.sy]; exact (t.shape _ h).1

include a b in
theorem high (same : i = j → w.length = w'.length) (big : 0 < B) (h : cart x ∈ T.walk.occupied) (e : x.2 = S.finish.2) :
    x.1 ≤ S.finish.1 := by
  have eq := congrArg Prod.fst e
  rcases a with s|⟨_,s⟩ <;> rcases b with t|⟨_,t⟩
  · exact s.high t h e
  · have := (s.bounded _ S.finish_mem).2; have := t.shape _ h; omega
  · rw [s.fy] at eq; dsimp at eq; have := (t.bounded x h).2; omega
  · rw [s.fy] at eq ⊢
    dsimp at eq ⊢
    have := t.shape _ h
    have := same (by omega)
    omega

theorem spread {m : ℕ} {W : Fin m → Word} (S : ∀ i, Strand (W i))
    (D : Fin m → Finset Grid.Key)
    (placed : ∀ i, Placed B G n i.val (D i) (S i))
    (sep : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (large : 0 < B) (count : (m:ℤ) ≤ 10*B) (zero : G.atX 0 = 0) (pos : 0 < n) :
    Spread B S :=
  ⟨large,count,fun i j ne => (placed i).disjoint (placed j) large
    (fun e => ne (Fin.ext e)) (sep i j ne),fun i _ h => (placed i).bounds h,
    fun i => (placed i).signs zero pos,
    fun i j _ => (placed i).low (placed j) large,
    fun i j _ => (placed i).high (placed j) (fun e => by rw [Fin.ext e]) large⟩

end Placed
end FccHP.Stack
