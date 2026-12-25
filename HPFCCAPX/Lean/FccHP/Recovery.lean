module

public import FccHP.Contiguous

/-! Recover the first pass from any one observed visit, including
a return pass encountered far from either turn. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {v : Site} {P : ℕ → f.Post L R T} {s a b l r m : ℕ}
  {i j i' j' : ℤ} {x y : Idx w} {A B C : ℕ → Idx w}

theorem restrict_pass {t : ℕ → Tag q} (p : L.Pass t l r A) (lo : l ≤ a) (hi : b ≤ r) :
    L.Pass t a b A :=
  ⟨fun s lower upper => p.mid s (lo.trans lower) (upper.trans hi),
    fun s lower upper => p.step s (lo.trans lower) (upper.trans_le hi)⟩

namespace Channel
variable (g : f.Channel L R T v n h P)
include g

theorem recover_second (top : r < h) (room : b+2*(r-l)+1 ≤ n)
    (ex : L.Excursion (fun z => (P z).tag) l r A B C)
    (lo : l ≤ s) (hi : s ≤ r) (seen : f.Seat v P s b (B s) i) :
    ∃ j, f.Seat v P l (b+2*(r-l)+1) (A l) j := by
  have two := g.locate_forward top.le (by omega) (restrict_pass ex.second lo le_rfl) seen
  obtain ⟨_,u⟩ := two _ hi le_rfl
  obtain ⟨_,_,t⟩ := g.close_turn top (by omega) u ex.close.symm
    (ex.first.mid _ ex.range le_rfl)
  have one := g.locate_backward top.le (by omega) ex.first t
  obtain ⟨_,y⟩ := one _ le_rfl ex.range
  exact ⟨_,y.enlarge (by omega)⟩

theorem recover (entry : f.Entry L R T v n P)
    (top : r < h) (room : b+3*(r-l)+2 ≤ n)
    (ex : L.Excursion (fun z => (P z).tag) l r A B C)
    (lo : l ≤ s) (hi : s ≤ r) (seen : f.Seat v P s b x i)
    (visit : x = A s ∨ x = B s ∨ x = C s) :
    ∃ j, f.Seat v P l (b+3*(r-l)+2) (A l) j := by
  rcases visit with rfl|rfl|rfl
  · have one := g.locate_backward (by omega : s ≤ h) (by omega)
      (restrict_pass ex.first le_rfl hi) seen
    obtain ⟨_,y⟩ := one _ le_rfl lo
    exact ⟨_,y.enlarge (by omega)⟩
  · obtain ⟨_,y⟩ := g.recover_second top (by omega) ex lo hi seen
    exact ⟨_,y.enlarge (by omega)⟩
  · have three := g.locate_backward (by omega : s ≤ h) (by omega)
      (restrict_pass ex.third le_rfl hi) seen
    obtain ⟨_,z⟩ := three _ le_rfl lo
    obtain ⟨_,_,t⟩ := g.open_turn entry (by omega) (by omega) z ex.start.symm
      (ex.second.mid _ le_rfl ex.range)
    obtain ⟨_,y⟩ := g.recover_second top (by omega) ex le_rfl ex.range t
    exact ⟨_,y.enlarge (by omega)⟩

theorem recover_block (entry : f.Entry L R T v n P)
    (top : r < h) (room : b+6*(r-l)+4 ≤ n)
    (ex : L.Excursion (fun z => (P z).tag) l r A B C)
    (lo : l ≤ s) (hi : s ≤ r) (seen : f.Seat v P s b x i)
    (visit : x = A s ∨ x = B s ∨ x = C s) :
    f.Contiguous v P l r (b+3*(r-l)+2+3*(r-l)+2) A B C := by
  obtain ⟨_,u⟩ := g.recover entry top (by omega) ex lo hi seen visit
  exact g.excursion entry top (by omega) ex u

end Channel
end FccHP.Fold
