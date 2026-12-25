module

public import FccHP.AlignedTurns

/-! Use the same exceptional sets as the physical clock theorem.
Each arm of every surviving center has a finite PP window with
accessible sites on both sides, even if that entire row turns. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {q k M R T n : ℕ} {L : Alphabet q k M}
  {f : Fold w} {i : Idx w}

def Window (A : f.Post L R T) (n : ℕ) :=
  ∃ y, f.Cut L R T (f.pos A.b.start) y A.dock.d A.dock.v A.dock.p A.dock.q (-(n : ℤ)) n

theorem Local.windows (g : f.Local L R T (f.pos i) (n+20*M))
    (scale : Scale R T M) (space : n+18*M+6 ≤ R/4) (mid : Center i) :
    f.Synchronized L R T i ∧
    ∀ b : Piece w k M, b.finish ∈ bonded i →
      ∃ A : f.Post L R T, A.i = i ∧ A.b = b ∧ Window A n := by
  have sync' := g.sync scale (by omega) mid
  refine ⟨sync',?_⟩
  intro b attach
  obtain ⟨A,hi,hb⟩ := sync'.exists_post b attach
  exact ⟨A,hi,hb,A.cut scale (by rw [hi]; exact g) space⟩

theorem row_windows (f : Fold w) (L : Alphabet q k M) (R T n : ℕ)
    (large : 10^8*M ≤ R) (align : 100*R ≤ T) (space : n+18*M+6 ≤ R/4) :
    ∃ E F G : Finset (Idx w),
      E.card * (T+1) ≤
        (f.deficit + (pieceSeeds w k M).card) * (2*R+200*T+211)^3 * (T+1) +
        288 * ((hs w).card * (24*R+13)) * (2*R+1)^3 ∧
      F.card * (2*(R/1000)+1) ≤ (hs w).card * 12 * tipCost M ∧
      G.card ≤ (E.card + F.card + (programSeeds w L).card) * (2*(n+20*M)+1)^3 ∧
      ∀ i : Idx w, i ∉ G → f.Local L R T (f.pos i) (n+20*M) ∧
        (Center i → f.Synchronized L R T i ∧
          ∀ b : Piece w k M, b.finish ∈ bonded i →
            ∃ A : f.Post L R T, A.i = i ∧ A.b = b ∧ Window A n) := by
  obtain ⟨E,F,G,c1,c2,c3,h⟩ := f.sync L R T (n+20*M) large align (by omega)
  refine ⟨E,F,G,c1,c2,c3,?_⟩
  intro i out
  have patch := (h i out).1
  exact ⟨patch,patch.windows ⟨large,align⟩ space⟩

end FccHP.Fold
