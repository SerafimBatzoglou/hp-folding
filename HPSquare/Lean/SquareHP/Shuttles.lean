module

public import SquareHP.ShuttlePorts
public import SquareHP.ShuttleCost
public import SquareHP.ApproachSpace

/-! Simultaneously draw the links between successive visit columns.
    All paths and supports are for the same arbitrary assignment.
    The links stop at the boundaries of the two visit columns. -/
@[expose] public section
namespace SquareHP.Rails.Instance.Assignment
open Draw
variable {A : Instance} (P : A.Assignment)

structure Shuttles (S : ℕ → Regions) : Prop where
  draw : ∀ i ∈ A.objects, i+1 ∈ A.objects →
    Bundle (westPort (P.colL i) (A.homeY i)) (westPort (P.colR (i+1)) (A.homeY (i+1)))
      (fun _ => P.shuttleLength i) (S i)
  room : ∀ i ∈ A.objects, i+1 ∈ A.objects → ∀ r, r ≤ 4 → ∀ p, S i r p → P.shuttleZone i p
  cost : ∀ i ∈ A.objects, i+1 ∈ A.objects → P.shuttleLength i % 2 = 0 ∧
    (P.shuttleLength i:ℤ) ≤ 4500*((A.s.m:ℤ)+1)*A.s.unitZ
  exclusive : ∀ i ∈ A.objects, i+1 ∈ A.objects → ∀ j ∈ A.objects, j+1 ∈ A.objects →
    ∀ r, r ≤ 4 → ∀ s, s ≤ 4 → ∀ p, S i r p → S j s p → i = j ∧ r = s
  train : ∀ i ∈ A.objects, i+1 ∈ A.objects → ∀ r, r ≤ 4 → ∀ s, s ≤ 4 → ∀ p,
    S i r p → A.trainSites s p → False
  visit : ∀ i ∈ A.objects, i+1 ∈ A.objects → ∀ j ∈ A.objects, ∀ r, r ≤ 4 → ∀ p, S i r p →
    P.PassRegion (A.s.visitAt j) p → P.colL j < p.1 → p.1 < P.colR j → False
  ports : ∀ i ∈ A.objects, i+1 ∈ A.objects → ∀ j ∈ A.objects, ∀ r, r ≤ 4 → ∀ p, S i r p →
    P.PassRegion (A.s.visitAt j) p → P.colL j ≤ p.1 → p.1 ≤ P.colR j →
    (j = i ∧ p = westPort (P.colL i) (A.homeY i) r) ∨
    (j = i+1 ∧ p = westPort (P.colR (i+1)) (A.homeY (i+1)) r)

theorem shuttles : ∃ S, P.Shuttles S := by
  have one (i : ℕ) (m : i ∈ A.objects) (n : i+1 ∈ A.objects) := P.shuttle m n
  choose! S T U path span using one
  let R (i : ℕ) := throughSites (S i) (T i) (U i)
  have room (i : ℕ) (m : i ∈ A.objects) (n : i+1 ∈ A.objects) (r : ℕ) (hr : r ≤ 4)
      (p : Site) (a : R i r p) := ShuttleRoom.zone P (span i m n) m n hr a
  refine ⟨R, path, room, fun _ => P.shuttle_cost, ?_, ?_, ?_, ?_⟩
  · intro i m n j h k r u s v p a b
    rcases lt_trichotomy i j with l|l|l
    · exact (P.shuttle_separate m h l (room i m n r u p a) (room j h k s v p b)).elim
    · subst j
      exact ⟨rfl,(path i m n).exclusive r u s v p a b⟩
    exact (P.shuttle_separate h m l (room j h k s v p b) (room i m n r u p a)).elim
  · exact fun i m n r u _ v p a => P.shuttle_train (room i m n r u p a) v
  · exact fun i m n _ h r u p a => P.shuttle_visit m h (room i m n r u p a)
  exact fun i m n _ h _ u _ a => ShuttleRoom.ports P (span i m n) m n h u a

theorem Shuttles.shaft {S : ℕ → Regions} (h : P.Shuttles S) {i j r : ℕ}
    (m : i ∈ A.objects) (n : i+1 ∈ A.objects) (v : j ∈ A.objects)
    (u : r ≤ 4) {p : Site} (a : S i r p) (b : P.shaft j p) : False := by
  apply h.visit i m n j v r u p a (P.shaft_clear v b).1
  all_goals
    have := P.col_order v
    have := P.room_across v
    have := A.s.slack_gap
    have z : 0 < A.s.unitZ := A.fixed.scale.pos
    unfold Assignment.shaft visitR at b
    simp only [colL,colR]
    omega

end SquareHP.Rails.Instance.Assignment
