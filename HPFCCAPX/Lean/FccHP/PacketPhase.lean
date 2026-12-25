module

public import FccHP.ProgramChannel

/-! Phase along an even-type packet. A unit is three successive steps,
of which only the last can be a turn. -/
@[expose] public section
namespace FccHP
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {v : Site} {P : ℕ → f.Post L R T}

theorem Tag.double_up {a : Tag q} (plus : a.plus = true) (room : a.idx.val+2 < q) :
    a.next.next.idx.val = a.idx.val+2 := by
  have := Tag.up_value a.idx
  have := Tag.up_value (Tag.up a.idx)
  simp only [Tag.next,plus,ite_true]
  omega

namespace Fold.Channel

theorem phase (g : f.Channel L R T v n h P)
    (zero : (P 0).tag.idx.val = 0) (plus : (P 0).tag.plus = true)
    (s : ℕ) (le : s ≤ h) (bound : 2*s < q) :
    (P s).tag.idx.val = 2*s ∧ (P s).tag.plus = true := by
  induction s with
  | zero => exact ⟨zero,plus⟩
  | succ s ih =>
    obtain ⟨e,t⟩ := ih (by omega) (by omega)
    rw [(g.step s le).2.1,Tag.double_up t (by omega)]
    exact ⟨by omega,t⟩

open Alphabet
variable {bits : ℕ} {positive : 0 < bits} {S : ℕ → f.Post (seven bits positive) R T}

theorem allowed (g : f.Channel (seven bits positive) R T v n h S)
    (zero : (S 0).tag.idx.val = 0) (plus : (S 0).tag.plus = true)
    (s : ℕ) (le : s ≤ h) (bound : s < 108*bits) :
    (seven bits positive).optional (S s).tag ↔ s%3 = 2 := by
  obtain ⟨a,b⟩ := g.phase zero plus s le (by unfold period; omega)
  change designated (S s).tag ↔ _
  rw [designated,a,b,ite_eq_left rfl]
  omega

theorem interior (g : f.Channel (seven bits positive) R T v n h S)
    (zero : (S 0).tag.idx.val = 0) (plus : (S 0).tag.plus = true)
    {s : ℕ} (lt : s < h) (bound : s < 108*bits) (internal : s%3 ≠ 2)
    {i : ℤ} (pad : -(n : ℤ) < i ∧ i < n) :
    f.Joined (seven bits positive) v (f.pos (S s).i) (S s).tag
      (f.pos (S (s+1)).i) (S (s+1)).tag.flip i i :=
  g.advance lt (fun h => internal ((g.allowed zero plus _ lt.le bound).mp h)) pad

end Fold.Channel
end FccHP
