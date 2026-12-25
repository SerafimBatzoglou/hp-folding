module

public import SquareHP.PrintSizes

/-! Row lookup and the complete distance program, including reversed arms. -/
@[expose] public section
namespace SquareHP.Binary.IO
open CubicHP.Machine CubicHP.Machine.Stack Rails
variable {U R : Type} {k : U → R} {x : U → Tape}

theorem owner_search (s : Size) (i : ℕ) :
    Nat.findGreatest (fun j => s.start j ≤ i) 20 = s.owner i := by
  have e : ∃ j, j = 20 ∨ i < s.start (j+1) := ⟨20, Or.inl rfl⟩
  change _ = Nat.find e
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨Nat.find_min' e (Or.inl rfl),?_,?_⟩
  · intro h
    have n := Nat.find_min e (show Nat.find e - 1 < Nat.find e by omega)
    rw [Nat.sub_add_cancel (by omega)] at n
    exact le_of_not_gt fun t => n (Or.inr t)
  intro j hj hb h
  have a := s.start_mono (show Nat.find e + 1 ≤ j from hj)
  have := Nat.find_spec e
  omega

theorem Measured.owner {s : U → Size} (d : Measured k x s) {i : U → ℕ} (a : Count k x i) :
    Count k x (fun u => (s u).owner (i u)) := by
  let n := fun _ : U => 20
  have z := (Fast.refl (tag k n) (seek x n)).first
  have t := (d.take Sigma.fst z).start (Count.index k x n)
  exact ((Count.const k x 20).greatest (fun u j => (s u).start j ≤ i u)
    (t.le (a.onSeek n))).congr (fun u => owner_search (s u) (i u))

variable {s : U → Size} {P : ∀ u, (s u).Schedule}

theorem schedule_spaced (d : Measured k x s) (l : Count k x (fun u => (P u).lead))
    (join : ∀ (V : Type) (f : V → U) (z : V → Tape) (i : V → ℕ),
      Fast (fun v => k (f v)) z (fun v => x (f v)) → Count (fun v => k (f v)) z i →
      Count (fun v => k (f v)) z (fun v => (P (f v)).join (i v)))
    (intra : ∀ (V : Type) (f : V → U) (z : V → Tape) (r j : V → ℕ),
      Fast (fun v => k (f v)) z (fun v => x (f v)) → Count (fun v => k (f v)) z r →
      Count (fun v => k (f v)) z j →
      Count (fun v => k (f v)) z (fun v => (P (f v)).intra (r v) (j v))) :
    Spaced k x (fun u => (P u).tape) := by
  refine ⟨d.total,l,?_⟩
  intro V f z i src a
  have m := d.take f src
  have t := m.owner a
  have e := m.start t.succ
  have j := pickN (lessN t (Count.const _ _ 11)) (a.sub (m.start t))
    (e.sub (a.add (Count.const _ _ 2)))
  exact pickN (a.succ.eq e) (join V f z _ src t)
    (intra V f z _ _ src (Measured.row t) j)

end SquareHP.Binary.IO
