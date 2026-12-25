module

public import SquareHP.GridRuns

/-! Crossing a horizontal interval. Only the appropriate endpoint of
    each lane may use a boundary line. This permits adjacent intervals
    to be glued without tracking their internal turns. -/
@[expose] public section
namespace SquareHP.Draw

def Offset (e : ℤ) := -2 ≤ e ∧ e ≤ 2

structure Tracks (a b y : ℤ) (n : ℕ) (R : Site → Prop) (S : ℤ → Site → Prop) : Prop where
  run : ∀ e, Offset e → Run (a,y+e) (b,y+e) (n+1) (S e)
  room : ∀ e, Offset e → ∀ p, S e p → R p
  span : ∀ e, Offset e → ∀ p, S e p →
    a ≤ p.1 ∧ p.1 ≤ b ∧ (p.1 = a ∨ p.1 = b → p.2 = y+e)
  unique : ∀ e, Offset e → ∀ f, Offset f → ∀ p, S e p → S f p → e = f

def Across (a b y : ℤ) (n : ℕ) (R : Site → Prop) := ∃ S, Tracks a b y n R S

namespace Across
variable {a b c y : ℤ} {n m : ℕ} {R : Site → Prop}

theorem straight (ord : a ≤ b) (fits : ∀ e, Offset e → ∀ p, horiz a b (y+e) p → R p) :
    Across a b y (b-a).toNat R := by
  refine ⟨fun e => horiz a b (y+e),fun _ _ => Run.eastward _ ord,fits,?_,?_⟩
  · exact fun _ _ _ h => ⟨h.2.1,h.2.2,fun _ => h.1⟩
  intro e _ f _ p u v
  unfold horiz at u v
  omega

theorem join (u : Across a b y n R) (v : Across b c y m R) : Across a c y (n+m) R := by
  obtain ⟨S,s⟩ := u
  obtain ⟨T,t⟩ := v
  have meet {e f : ℤ} (i : Offset e) (j : Offset f) {p : Site} (l : S e p) (r : T f p) :
      p = (b,y+e) ∧ e = f := by
    have d := s.span _ i _ l
    have g := t.span _ j _ r
    simp only [Prod.ext_iff]
    omega
  refine ⟨fun e p => S e p ∨ T e p,?_,?_,?_,?_⟩
  · exact fun e i => (s.run e i).connect (t.run e i) (fun _ l r => (meet i i l r).1)
  · exact fun e i p d => d.elim (s.room e i p) (t.room e i p)
  · intro e i p d
    have ab : a ≤ b := by
      obtain ⟨pos,F,_,_,_,_,w⟩ := s.run e i
      have := s.span e i _ (w _ pos)
      omega
    have bc : b ≤ c := by
      obtain ⟨pos,F,_,_,_,_,w⟩ := t.run e i
      have := t.span e i _ (w _ pos)
      omega
    rcases d with l|r
    · have := s.span _ i _ l
      omega
    have := t.span _ i _ r
    omega
  intro e i f j p d h
  rcases d with l|r <;> rcases h with g|k
  · exact s.unique _ i _ j _ l g
  · exact (meet i j l k).2
  · exact (meet j i g r).2.symm
  exact t.unique _ i _ j _ r k

end Across
end SquareHP.Draw
