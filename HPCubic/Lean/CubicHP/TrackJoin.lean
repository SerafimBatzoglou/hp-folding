module

public import CubicHP.TrackBoard

/-! Join a paid prefix and one more part. Internally shared centers
belong to the later part, so no two different times can hit a seam. -/
@[expose] public section
namespace CubicHP.Ratio.Slide.Board
open Weave

variable {s : Board} {a b i j : ℕ} {f g : Line} {free : Bool}

theorem Draw.nonneg (d : s.Draw free f) (v : i ≤ s.duration) :
    0 ≤ X (f i) + Y (f i) := by
  rcases v.eq_or_lt with rfl|l
  · rw [duration,d.pins _ le_rfl]
    simp [X,Y,diag]
  exact (d.zone i l).low

theorem Slab.shift {p : Site} (u : a ≤ b) (m : Slab (b-a) free p) :
    Slab b free (move a p) := by
  obtain ⟨x,y,z,v⟩ := m
  rw [Int.natCast_sub u] at v
  constructor <;> simp only [move,X,Y,Z] at * <;> try omega
  rcases v with t|⟨e,t⟩
  · exact Or.inl (by omega)
  exact Or.inr ⟨e,by omega⟩

theorem Slab.extend {p : Site} (u : a < b) (m : Slab a false p) :
    Slab b free p := by
  have := m.high
  exact ⟨m.side,m.depth,m.low,Or.inl (by omega)⟩

theorem Draw.append (h : s.OK) (l : a < b) (u : b ≤ s.width)
    (d : (s.upto a).Draw false f) (r : (s.part a b).Draw free g)
    (at_part : ∀ j ≤ s.time b - s.time a, f (s.time a + j) = move a (g j)) :
    (s.upto b).Draw free f := by
  have gap := h.strict l u
  have eq : ∀ i, s.time a ≤ i → i ≤ s.time b → f i = move a (g (i-s.time a)) := by
    intro i x y
    rw [← at_part (i-s.time a) (by omega),Nat.add_sub_of_le x]
  have left : ∀ i, i < s.time a → X (f i) + Y (f i) < 2*(a:ℤ) := by
    intro i x
    have v : Slab a false (f i) := d.zone i x
    exact v.high.resolve_right fun y => Bool.false_ne_true y.1
  have right : ∀ i, s.time a ≤ i → i ≤ s.time b → 2*(a:ℤ) ≤ X (f i) + Y (f i) := by
    intro i x y
    rw [eq i x y]
    have v := r.nonneg (i := i-s.time a) (by rw [part_length s l.le]; omega)
    simp only [X,Y,move] at *
    omega
  constructor
  · change Weave.Run f (s.time b)
    constructor
    · intro i v j w e
      by_cases x : i < s.time a
      · by_cases y : j < s.time a
        · exact d.run.simple i x.le j y.le e
        have q := left i x
        rw [e] at q
        exact False.elim (q.not_ge (right j (by omega) w))
      by_cases y : j < s.time a
      · have q := left j y
        rw [← e] at q
        exact False.elim (q.not_ge (right i (by omega) v))
      rw [eq i (by omega) v,eq j (by omega) w] at e
      have := r.run.simple (i-s.time a) (by rw [part_length s l.le]; omega)
        (j-s.time a) (by rw [part_length s l.le]; omega) (move_inj a e)
      omega
    intro i v
    by_cases x : i < s.time a
    · exact d.run.step i x
    rw [eq i (by omega) v.le,eq (i+1) (by omega) v,show i+1-s.time a = i-s.time a+1 by omega]
    exact move_adj _ (r.run.step _ (by rw [part_length s l.le]; omega))
  · intro i v
    change i < s.time b at v
    by_cases x : i < s.time a
    · exact Slab.extend l (d.zone i x)
    rw [eq i (by omega) v.le]
    exact Slab.shift l.le (r.zone _ (by rw [part_length s l.le]; omega))
  · intro i v
    change i ≤ b at v
    by_cases x : i ≤ a
    · exact d.pins _ x
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ i by omega)
    change f (s.time (a+j)) = _
    have q : g (s.time (a+j)-s.time a) = diag j := r.pins j (show j ≤ b-a by omega)
    rw [eq _ (h.le (by omega) (by omega)) (h.le v u),q,move_diag]
  have m : Wins f (s.time a) s.H (s.due a) := d.score
  have v := m.append (move_wins a r.score) (fun j w => at_part j (by
    rwa [part_length s l.le] at w)) (fun _ _ x => x)
  rw [part_length s l.le,part_charge s l.le,Nat.add_sub_of_le gap.le,
    Nat.add_sub_of_le (h.mono l.le u)] at v
  exact v

end CubicHP.Ratio.Slide.Board
