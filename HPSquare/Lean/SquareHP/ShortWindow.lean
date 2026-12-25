module

public import SquareHP.Windows

/-! On a cheap block window the four numbers use four distinct intervals.
    Any two spacer positions covered by the window on a single row differ
    by less than 13g/4. -/
@[expose] public section
namespace SquareHP.Rails
variable {n k : ℕ}

namespace Grid
variable (G : Grid n k) (r : Fin 5) {base g t j : ℕ}
    (frame : G.Framed r base g t) (h : j ≤ t)

include frame h

theorem inside {u : ℕ} (b : u ≤ 3) :
    (G r).holder (codePos base g j u) ∈ G.marks r base g j := by
  have left : codePos base g j 0 ≤ codePos base g j u := by
    unfold codePos
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have right : codePos base g j u ≤ codePos base g j 3 := by
    unfold codePos
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  exact Finset.mem_Icc.mpr ⟨(frame j h 0 (by decide)).ordered (frame j h u b) left,
    (frame j h u b).ordered (frame j h 3 le_rfl) right⟩

theorem increasing (cheap : 4*G.charge (G.marks r base g j) < g)
    {u v : ℕ} (lt : u < v) (bv : v ≤ 3) :
    (G r).holder (codePos base g j u) < (G r).holder (codePos base g j v) := by
  have diff : codePos base g j u + g ≤ codePos base g j v := by
    unfold codePos
    rw [Nat.add_assoc,← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have a := frame j h u (by omega)
  have b := frame j h v bv
  rcases eq_or_lt_of_le (a.ordered b (by omega)) with eq|e
  · let i := (G r).holder (codePos base g j v)
    have p : (G r).skipped i ≤ G.cost i :=
      Finset.single_le_sum (f := fun x => (G x).skipped i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    have q : G.cost i ≤ G.charge (G.marks r base g j) :=
      Finset.single_le_sum (f := G.cost) (fun _ _ => Nat.zero_le _) (G.inside r frame h bv)
    rw [eq] at a
    have lo := a.2.1
    have hi := b.2.2
    unfold RankList.skipped i at p
    unfold i at q
    omega
  · exact e

theorem span (cheap : 4*G.charge (G.marks r base g j) < g)
    {a b x y : ℕ} {s : Fin 5}
    (u : a ∈ G.marks r base g j) (v : b ∈ G.marks r base g j)
    (p : (G s).Holds a x) (q : (G s).Holds b y) :
    4*y < 4*x + 13*g := by
  let L := (G r).holder (codePos base g j 0)
  let H := (G r).holder (codePos base g j 3)
  have la : L ≤ a := (Finset.mem_Icc.mp u).1
  have hb : b ≤ H := (Finset.mem_Icc.mp v).2
  have lt : L < H := G.increasing r frame h cheap (by decide : 0 < 3) le_rfl
  have range : H ≤ L + 3*g := by
    have w := (frame j h 0 (by decide)).offset
    have z := (frame j h 3 le_rfl).offset
    have e : codePos base g j 3 = codePos base g j 0 + 3*g := by
      simp [codePos,Nat.add_mul,Nat.add_assoc]
    have mono := (G r).spent_mono (show L+1 ≤ H from lt)
    unfold L H at *
    omega
  have charge : G.charge (Finset.Ico L (H+1)) = G.charge (G.marks r base g j) := by
    have eq : Finset.Ico L (H+1) = Finset.Icc L H := by
      ext i
      rw [Finset.mem_Ico,Finset.mem_Icc]
      omega
    rw [eq]
    rfl
  have d := G.row_charge s (show L ≤ H+1 by omega)
  rw [charge] at d
  have := (G s).spent_mono la
  have := (G s).spent_mono (Nat.add_le_add_right hb 1)
  have := p.offset
  have := q.offset
  omega

end Grid
end SquareHP.Rails
