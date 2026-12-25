module

public import SquareFold.ArcTrimEnds

/-! Lift the last Y arc through the beginning of the period. The
centers remaining after trimming can use either of the two arcs. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {i : Bool} {U V T A B C D : Finset ℤ}
  {a c d e u : ℤ}

def Limited (b : Board w) (top : ℕ) : Prop :=
  ∀ {i : Bool} {T A B C D}, Four b i T A B C D →
    min A.card D.card + min B.card C.card ≤ top

abbrev Short (b : Board w) := Limited b 13

theorem limited_witness (b : Board w) (top : ℕ) :
    ∃ f : Fold w, paid f b.sites < 2*(top+1) → Limited b top := by
  by_cases ok : Limited b top
  · exact ⟨line w,fun _ => ok⟩
  unfold Limited at ok
  push Not at ok
  obtain ⟨_,_,_,_,_,_,h,bad⟩ := ok
  obtain ⟨f,price⟩ := h.mixed
  exact ⟨f,fun _ => by omega⟩

theorem short_witness (b : Board w) :
    ∃ f : Fold w, paid f b.sites < 27 → Short b := by
  obtain ⟨f,k⟩ := limited_witness b 13
  exact ⟨f,fun m => k (by omega)⟩

theorem Limited.both {top : ℕ} (z : Limited b top) (h : Four b i T A B C D) :
    min A.card D.card + min B.card C.card ≤ top ∧
    min A.card B.card + min D.card C.card ≤ top := by
  have p := z h.rotate
  rw [shift_card,min_comm B.card A.card,min_comm C.card D.card] at p
  exact ⟨z h,p⟩

theorem fixed (b : Board w) (h : ∀ x ∈ A, a < x) :
    A.image (roll b.n (a+1)) = A := by
  apply Finset.image_congr (g := id) _ |>.trans
  · exact Finset.image_id
  intro x m
  simp only [roll,ite_eq_right (show ¬ x < a+1 by have := h x m; omega),id]

theorem across (bound : ∀ x ∈ A, x < e)
    (last : ∀ y ∈ D, u ≤ y ∧ (y ≤ a ∨ e ≤ y)) (_lo : a < e) (hi : e ≤ u+b.n) :
    Before A (D.image (roll b.n (a+1))) := by
  intro x i y j
  obtain ⟨z,m,rfl⟩ := Finset.mem_image.mp j
  have := bound x i
  have := last z m
  unfold roll
  split <;> omega

theorem arrange (tight : Tight b.n T)
    (p : Group b T true A) (q : Group b T false B) (r : Group b T true C) (s : Group b T false D)
    (lo : a < e) (hi : e ≤ u+b.n) (cd : c ≤ d)
    (left : ∀ x ∈ A, a < x ∧ x < c)
    (middle : ∀ x ∈ B, c ≤ x ∧ x ≤ d)
    (right : ∀ x ∈ C, d < x ∧ x < e)
    (last : ∀ y ∈ D, u ≤ y ∧ (y ≤ a ∨ e ≤ y))
    (ac : a < c) (de : d < e) :
    ∃ D', D'.card = D.card ∧
      Four b true (T.image (roll b.n (a+1))) A B C D' := by
  have pa := p.rolled (a+1)
  have qa := q.rolled (a+1)
  have ra := r.rolled (a+1)
  rw [fixed b (a := a) (fun x h => (left x h).1)] at pa
  rw [fixed b (a := a) (fun x h => ac.trans_le (middle x h).1)] at qa
  rw [fixed b (a := a) (fun x h => (ac.trans_le cd).trans (right x h).1)] at ra
  refine ⟨_,tight.roll_card b.pos s.1 (a+1),
    tight.rolled _ b.even,pa,qa,ra,s.rolled (a+1),?_,?_,?_,?_,?_,?_⟩
  · exact fun x i y j => (left x i).2.trans_le (middle y j).1
  · exact fun x i y j => ((left x i).2.trans_le cd).trans (right y j).1
  · exact across (fun x i => ((left x i).2.trans_le cd).trans de) last lo hi
  · exact fun x i y j => (middle x i).2.trans_lt (right y j).1
  · exact across (fun x i => (middle x i).2.trans_lt de) last lo hi
  exact across (fun x i => (right x i).2) last lo hi

end SquareFold.Swing.Arcs
