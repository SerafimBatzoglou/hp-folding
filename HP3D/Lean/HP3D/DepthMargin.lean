module

public import HP3D.DepthTrim

/-! At positive width rate, neither discarded flank can be long. Replace the panel by one with certified margins, preserving all posts. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
variable {j m s : ℕ} {χ V δ : ℝ} {p : ℕ → ℝ} {a : Gaps}

theorem Quality.short (q : Quality j χ V p δ m a) (e : δ ≤ 1) (g : 0 < χ)
    (l : 100 ≤ (m:ℝ)*χ) {u x y : Gaps} (h : a=x++u++y)
    (c : (stream j u).length ≤ 41) : u.length ≤ m := by
  by_contra! b
  have v := (abs_le.mp (q.2.2.2 _ _ _ h b.le).1).1
  have r : ((stream j u).length:ℝ) ≤ 41 := by exact_mod_cast c
  have y := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr b.le) g.le
  have z := mul_le_mul_of_nonneg_right e (show 0 ≤ χ*u.length by positivity)
  linarith only [v,r,z,l,y]

theorem Quality.select (q : Quality j χ V p δ m a) (hj : j < 12) (e : δ ≤ 1) (g : 0 < χ)
    (l : 100 ≤ (m:ℝ)*χ) (r : Panel j χ V p δ s a) :
    ∃ t : Panel j χ V p δ s a, t.row.len=r.row.len ∧ a.length ≤ t.row.word.length+2*m := by
  rcases trim j a with u|⟨v,x,y,b,c,_,d,f⟩
  · have y := r.ready.width
    have := r.row.wide
    simp only [stream,u,List.flatMap_nil,List.length_nil] at y
    omega
  have ready : Prepared (j:=j) p δ s a v :=
    ⟨b,⟨x,y,c⟩,by rw [Row.posts,b,← stream,← r.ready.posts]; exact r.ready.uniform⟩
  refine ⟨⟨v,ready,fun x z => ready.bound hj x z q.2.1 q.2.2.1⟩,
    ready.width.trans r.ready.width.symm,?_⟩
  have x' := q.short e g l (x:=[]) (y:=v.word++y) (u:=x) (by simpa using c) (by omega)
  have y' := q.short e g l (x:=x++v.word) (y:=[]) (u:=y) (by simpa using c) f
  change a.length ≤ v.word.length+2*m
  rw [c,List.length_append,List.length_append]
  omega

end

end HP3D.Profile.Runs.Depth
