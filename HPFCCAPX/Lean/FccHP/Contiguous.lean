module

public import FccHP.Excursion

/-! The return pass is sandwiched between the two forward passes at
every chronological section. The same sign works on the whole span. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {q k M n R T h : ℕ} {L : Alphabet q k M}
  {v : Site} {P : ℕ → f.Post L R T} {s a b l r m : ℕ}
  {i j i' j' : ℤ} {x y : Idx w} {A B C : ℕ → Idx w}

def Contiguous (f : Fold w) (v : Site) (P : ℕ → f.Post L R T)
    (l r m : ℕ) (A B C : ℕ → Idx w) :=
  ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ s, l ≤ s → s ≤ r →
    ∃ j, f.Seat v P s m (A s) (j-d) ∧ f.Seat v P s m (B s) j ∧ f.Seat v P s m (C s) (j+d)

theorem Channel.contiguous (g : f.Channel L R T v n h P) (top : r ≤ h)
    (bound : m ≤ n) (ex : L.Excursion (fun z => (P z).tag) l r A B C)
    (visits : f.ThreePasses v P l r m A B C) :
    f.Contiguous v P l r m A B C := by
  obtain ⟨i₀,u⟩ := visits.one _ le_rfl ex.range
  obtain ⟨j₀,k₀,t,z,op⟩ := visits.opening
  obtain ⟨i₁,j₁,u',t',cl⟩ := visits.closing
  have ab {s : ℕ} {i j : ℤ} (lo : l ≤ s) (hi : s ≤ r) (h₁ : f.Seat v P s m (A s) i)
      (h₂ : f.Seat v P s m (B s) j) := g.separation top ex.first ex.second
    (visits.one.enlarge bound) (visits.two.enlarge bound) lo hi (u.enlarge bound)
    (t.enlarge bound) (h₁.enlarge bound) (h₂.enlarge bound)
  have atEnd := ab ex.range le_rfl u' t'
  have unequal := u.ne z (ex.separate _ le_rfl ex.range)
  have sign : j₀-i₀ = k₀-j₀ := by omega
  refine ⟨k₀-j₀,by omega,?_⟩
  intro s lo hi
  obtain ⟨a,one⟩ := visits.one _ lo hi
  obtain ⟨b,two⟩ := visits.two _ lo hi
  obtain ⟨c,three⟩ := visits.three _ lo hi
  have left := ab lo hi one two
  have right := g.separation top ex.second ex.third (visits.two.enlarge bound)
    (visits.three.enlarge bound) lo hi (t.enlarge bound) (z.enlarge bound)
    (two.enlarge bound) (three.enlarge bound)
  exact ⟨b,by rw [show b-(k₀-j₀) = a by omega]; exact one,two,
    by rw [show b+(k₀-j₀) = c by omega]; exact three⟩

theorem Channel.excursion (g : f.Channel L R T v n h P) (entry : f.Entry L R T v n P)
    (top : r < h) (room : b+3*(r-l)+2 ≤ n)
    (ex : L.Excursion (fun z => (P z).tag) l r A B C) (init : f.Seat v P l b (A l) i) :
    f.Contiguous v P l r (b+3*(r-l)+2) A B C :=
  g.contiguous top.le room ex (g.lift_three entry top room ex init)

end FccHP.Fold
