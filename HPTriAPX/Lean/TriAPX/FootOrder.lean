module
public import TriAPX.WalkTiming

/-! Each successive row extends farther out on both sides. At a
shared turn compare the outer and inner feet of the same socket. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Lane
variable {P : Dimensions} (r s : P.Lane) (h : r.i < s.i)
include h

theorem footOrder (f : Bool) :
    r.ix f < s.ix f ∨ (r.ix f = s.ix f ∧ f ≠ r.forward ∧ f = s.forward) := by
  have a : r.ix f = P.initial f+r.turnAt f/2 := by
    unfold ix atTurn
    rw [(r.sides f).1]
  have b : s.ix f = P.initial f+s.turnAt f/2 := by
    unfold ix atTurn
    rw [(s.sides f).1]
  have := r.valid
  rw [a,b]
  unfold turnAt forward
  cases f <;> simp only [Bool.false_eq,decide_eq_true_eq,decide_eq_false_iff_not,
    ne_eq,Bool.true_eq] <;> split_ifs <;> omega

omit h in
private theorem outL {E x y w v : ℤ} (f g : Bool) (p : 10 ≤ E)
    (q : 200*E ≤ x-y) (a : 4 ≤ w ∧ w ≤ E) (b : 4 ≤ v) :
    (if g then y+10 else y-v-10) < if f then x+10 else x-w-10 := by split_ifs <;> omega

omit h in
private theorem outR {E x y w v : ℤ} (f g : Bool) (p : 10 ≤ E)
    (q : 200*E ≤ y-x) (a : 4 ≤ w ∧ w ≤ E) (b : 4 ≤ v) :
    (if f then x+w+10 else x-10) < if g then y+v+10 else y-10 := by split_ifs <;> omega

omit h in
private theorem sameL {x y v : ℤ} {f g : Bool} (p : x = y) (b : 4 ≤ v)
    (t : false ≠ f) (u : false = g) (w : ℤ) :
    (if g then y+10 else y-v-10) < if f then x+10 else x-w-10 := by
  subst g; cases f <;> simp at *; omega

omit h in
private theorem sameR {x y v : ℤ} {f g : Bool} (p : x = y) (b : 4 ≤ v)
    (t : true ≠ f) (u : true = g) (w : ℤ) :
    (if f then x+w+10 else x-10) < if g then y+v+10 else y-10 := by
  subst g; cases f <;> simp at *; omega

omit h in
theorem spacingX (f : Bool) (p : r.ix f < s.ix f) :
    200*P.E ≤ if f then s.x f-r.x f else r.x f-s.x f :=
  P.spaced f p (s.range f).2

omit h in
theorem sameX (f : Bool) (p : r.ix f = s.ix f) : r.x f = s.x f :=
  congrArg (P.relative f) p

omit h in
theorem ltLeft (e : r.ix false < s.ix false) : s.left < r.left := by
  have q := r.spacingX s false e
  simp only [Bool.false_eq_true,ite_false] at q
  have p : 4 ≤ r.width false ∧ r.width false ≤ P.E := P.widthBound false (r.ix false)
  unfold left
  exact outL r.forward s.forward (P.room.1.trans P.room.2.1) q p (s.margin false).1

theorem fartherLeft : s.left < r.left := by
  rcases r.footOrder s h false with e|⟨e,t,u⟩
  · exact r.ltLeft s e
  unfold left
  have p := r.sameX s false e
  exact sameL p (s.margin false).1 t u (r.width false)

theorem fartherRight : r.right < s.right := by
  rcases r.footOrder s h true with e|⟨e,t,u⟩
  · have q : 200*P.E ≤ s.x true-r.x true :=
      r.spacingX s true e
    have p : 4 ≤ r.width true ∧ r.width true ≤ P.E := P.widthBound true (r.ix true)
    exact outR r.forward s.forward (P.room.1.trans P.room.2.1) q p (s.margin true).1
  have p := r.sameX s true e
  exact sameR p (s.margin true).1 t u (r.width true)

end TriAPX.Patch.Dimensions.Lane
