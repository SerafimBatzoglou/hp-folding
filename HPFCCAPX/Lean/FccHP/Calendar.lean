module

public import FccHP.Visible

/-! The packet calendar is intrinsic to the word. Transport its
strand specification to the signed labels of a recovered channel. -/
@[expose] public section
namespace FccHP.Alphabet
variable {w : Word} {q k M h l r : ℕ} {L : Alphabet q k M}
  {A B C : ℕ → Idx w} {U : ℕ → Idx w → Prop} {a t : ℕ → Tag q}

theorem Pass.relabel (g : L.Pass a l r A) (top : r < h) (e : ∀ s, s < h → a s = t s) :
    L.Pass t l r A := by
  refine ⟨g.mid,?_⟩
  intro s lo hi
  rw [← e s (by omega),← e (s+1) (by omega)]
  exact g.step s lo hi

theorem Excursion.relabel (g : L.Excursion a l r A B C)
    (top : r < h) (e : ∀ s, s < h → a s = t s) : L.Excursion t l r A B C := by
  have := g.range
  exact ⟨g.range,g.first.relabel top e,g.second.relabel top e,g.third.relabel top e,
    by rw [← e r top]; exact g.close,by rw [← e l (by omega)]; exact g.start,g.separate⟩

theorem Strand.relabel (g : L.Strand a h U) (e : ∀ s, s < h → a s = t s) :
    L.Strand t h U := by
  constructor
  · intro s lt
    rcases g.row s lt with one|⟨i,j,A,B,C,top,ex,rest⟩
    · exact .inl one
    · exact .inr ⟨_,_,_,_,_,top,ex.relabel top e,rest⟩
  · intro s lt
    rw [← e s (by omega),← e (s+1) lt]
    exact g.bridge s lt

def calendar (bits : ℕ) (pos : 0 < bits) (s : ℕ) : Tag (period bits) :=
  ⟨⟨2*s % period bits,Nat.mod_lt _ (by unfold period; omega)⟩,true⟩

theorem calendar_zero (bits : ℕ) (pos : 0 < bits) : (calendar bits pos 0).idx.val = 0 := by
  simp [calendar]

theorem room {bits : ℕ} (pos : 0 < bits) : 12*(108*bits)+7 ≤ radius bits := by
  have lo := Nat.le_mul_of_pos_right (period bits) (by unfold cap base; omega : 0 < cap bits)
  rw [radius,Nat.mul_assoc]
  unfold period at *
  omega

end FccHP.Alphabet
