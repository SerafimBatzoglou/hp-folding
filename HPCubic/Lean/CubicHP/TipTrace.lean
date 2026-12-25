module

public import CubicHP.TipArc

/-! A trace owns the first point of each step. Include the last
endpoint as a separate singleton in all separation checks. -/
@[expose] public section
namespace CubicHP.Ratio.Double.Tip
open Weave
open Elastic (Arc Segment Trace width shape Ready)

def first (z : Site) : Segment → Site
  | [] => z
  | e::_ => e.p

def cover (z : Site) (s : Segment) := s.flatMap tubes ++ [dot z]

def legal (z : Site) : Segment → Bool
  | [] => true
  | e::es => checkArc e && e.q = first z es &&
      splitTubes (tubes e) (cover z es) && legal z es

def paint (z : Site) : Trace → Line
  | [] => fun _ => z
  | (e,h)::es => fun j =>
    if j < 2*h+1 then arc e h j else paint z es (j-(2*h+1))

variable {i j h : ℕ} {z : Site} {l : Trace} {e : Arc}

@[simp] theorem start_paint (z : Site) (l : Trace) : paint z l 0 = first z (Elastic.shape l) := by
  cases l with
  | nil => rfl
  | cons w l => obtain ⟨e,h⟩ := w; simp [paint,first]

@[simp] theorem end_paint (z : Site) (l : Trace) : paint z l (width l) = z := by
  induction l with
  | nil => rfl
  | cons w l ih => obtain ⟨e,h⟩ := w; simp [paint,width,ih]

theorem paint_append (z : Site) (l m : Trace) (i : ℕ) :
    paint z (l++m) (width l+i) = paint z m i := by
  induction l with
  | nil => simp [width]
  | cons w l ih =>
    obtain ⟨e,h⟩ := w
    simp only [List.cons_append,width,paint]
    rw [Nat.add_assoc (2*h+1),ite_eq_right (by omega),Nat.add_sub_cancel_left,ih]

theorem paint_tail (z : Site) (l : Trace) (e : Arc) (h : ℕ) (b : 2*h+1 ≤ j) :
    paint z ((e,h)::l) j = paint z l (j-(2*h+1)) := by
  simp only [paint,ite_eq_right b.not_gt]

theorem paint_head (c : e.q = first z (Elastic.shape l)) (b : i ≤ 2*h+1) :
    paint z ((e,h)::l) i = arc e h i := by
  rcases b.eq_or_lt with rfl|u
  · rw [paint_tail _ _ _ _ le_rfl,Nat.sub_self,start_paint,end_arc,c]
  simp only [paint,ite_eq_left u]


structure Valid (z : Site) (l : Trace) : Prop where
  run : Weave.Run (paint z l) (width l)
  covered : ∀ i ≤ width l, ∃ b ∈ cover z (shape l), b.has (paint z l i)

theorem valid (ok : legal z (shape l)) (r : Elastic.Ready l) : Valid z l := by
  induction l with
  | nil =>
    refine ⟨⟨?_,?_⟩,fun _ _ => ⟨dot z,by simp [cover,shape],at_dot _⟩⟩ <;> simp [width]
  | cons w l ih =>
    obtain ⟨e,h⟩ := w
    simp only [Elastic.shape_cons,legal,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨a,c⟩,b⟩,v⟩ := ok
    have t := ih v (fun _ _ u => r _ _ (List.mem_cons_of_mem _ u))
    have fix := r e h (List.mem_cons_self ..)
    have left := arc_run a fix
    have dis : ∀ i < 2*h+1, ∀ j ≤ width l, arc e h i ≠ paint z l j :=
      fun _ hi _ hj => separate b (arc_covered fix hi) (t.covered _ hj)
    constructor
    · constructor
      · intro i hi j hj eq
        rw [width] at hi hj
        simp only [paint] at eq
        split_ifs at eq with x y y
        · exact left.simple _ x.le _ y.le eq
        · exact False.elim (dis i x _ (by omega) eq)
        · exact False.elim (dis j y _ (by omega) eq.symm)
        have := t.run.simple _ (by omega) _ (by omega) eq
        omega
      intro i hi
      rw [width] at hi
      by_cases x : i < 2*h+1
      · rw [paint_head c x.le,paint_head c x]
        exact left.step i x
      rw [paint_tail _ _ _ _ (by omega),paint_tail _ _ _ _ (by omega),
        show i+1-(2*h+1) = i-(2*h+1)+1 by omega]
      exact t.run.step _ (by omega)
    intro i hi
    rw [width] at hi
    simp only [paint,Elastic.shape_cons,cover,List.flatMap_cons,List.append_assoc]
    split
    · obtain ⟨A,u,s⟩ := arc_covered fix (show i < _ by omega)
      exact ⟨A,List.mem_append_left _ u,s⟩
    obtain ⟨A,u,s⟩ := t.covered (i-(2*h+1)) (by omega)
    exact ⟨A,List.mem_append_right _ u,s⟩

instance (p : Site) : Decidable (Clear p) := by unfold Clear; infer_instance

def safe (s z : Site) (t : Tube) : Bool :=
  decide (Clear t.root) || (t.sign = 0 && (t.root = s || t.root = z))

theorem safe_mem {s p : Site} {t : Tube} (ok : safe s z t) (b : t.has p) :
    Clear p ∨ p = s ∨ p = z := by
  simp only [safe,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with a|⟨a,c⟩
  · left
    unfold Clear
    rw [b.1,b.2.1]
    exact a
  have e : p = t.root := Prod.ext b.1 (Prod.ext b.2.1
    (le_antisymm (b.2.2.2 a.le) (b.2.2.1 a.ge)))
  exact .inr (e.symm ▸ c)

end CubicHP.Ratio.Double.Tip
