module

public import CubicHP.ElasticArc

/-! Validation of a fixed skeleton works simultaneously at all
nonnegative detour heights, without a bound on their sum. -/
@[expose] public section
namespace CubicHP.Ratio.Elastic
open Weave

abbrev Segment := List Arc
abbrev Trace := List (Arc × ℕ)

def start : Segment → Site
  | [] => (1,1,0)
  | e::_ => e.p

def region (s : Segment) := s.flatMap Arc.boxes

def legal : Segment → Bool
  | [] => true
  | e::es => e.check && e.q = start es &&
      e.boxes.all (fun a => (region es).all (Box.apart a)) && legal es

def shape (l : Trace) : Segment := l.map Prod.fst

def Ready (l : Trace) := ∀ e h, (e,h) ∈ l → e.kind = .fixed → h = 0

def width : Trace → ℕ
  | [] => 0
  | (_,h)::es => 2*h+1 + width es

def paint : Trace → Line
  | [] => fun _ => (1,1,0)
  | (e,h)::es => fun j =>
    if j < 2*h+1 then e.draw h j else paint es (j-(2*h+1))

def Clear (x : Site) := Home x ∨ Outside false false false x

theorem Clear.ne {x : Site} (a : Clear x) : x ≠ (1,1,0) := by
  rintro rfl
  rcases a with b|b
  · exact (by decide : ¬ X (1,1,0) = 0) b.1
  exact (by decide : ¬ X (1,1,0) ≤ 0) b.left

variable {l m : Trace} {e : Arc} {i j h : ℕ}

@[simp] theorem shape_cons : shape ((e,h)::l) = e :: shape l := rfl

@[simp] theorem start_paint (l : Trace) : paint l 0 = start (shape l) := by
  cases l with
  | nil => rfl
  | cons z l => obtain ⟨e,h⟩ := z; simp [paint,Arc.beginAt,start]

@[simp] theorem end_paint (l : Trace) : paint l (width l) = (1,1,0) := by
  induction l with
  | nil => rfl
  | cons z l ih => obtain ⟨e,h⟩ := z; simp [paint,width,ih]

@[simp] theorem width_append (l m : Trace) : width (l++m) = width l + width m := by
  induction l with
  | nil => simp [width]
  | cons z l ih => obtain ⟨e,h⟩ := z; simp [width,ih,Nat.add_assoc]

theorem paint_append (l m : Trace) (i : ℕ) :
    paint (l++m) (width l+i) = paint m i := by
  induction l with
  | nil => simp [width]
  | cons z l ih =>
    obtain ⟨e,h⟩ := z
    simp only [List.cons_append,width,paint]
    rw [Nat.add_assoc (2*h+1),ite_eq_right (by omega),Nat.add_sub_cancel_left,ih]

theorem paint_tail (l : Trace) (e : Arc) (h : ℕ) (b : 2*h+1 ≤ j) :
    paint ((e,h)::l) j = paint l (j-(2*h+1)) := by
  simp only [paint,ite_eq_right b.not_gt]

theorem paint_head (c : e.q = start (shape l)) (b : i ≤ 2*h+1) :
    paint ((e,h)::l) i = e.draw h i := by
  rcases b.eq_or_lt with rfl|u
  · rw [paint_tail _ _ _ le_rfl,Nat.sub_self,start_paint,e.endAt,c]
  simp only [paint,ite_eq_left u]

/-- Interior coverage is retained to separate a newly prepended edge. -/
structure Valid (l : Trace) : Prop where
  run : Weave.Run (paint l) (width l)
  inside : ∀ i < width l, Clear (paint l i)
  cover : ∀ i < width l, ∃ b ∈ region (shape l), b.Has (paint l i)

theorem valid (ok : legal (shape l)) (r : Ready l) : Valid l := by
  induction l with
  | nil =>
    refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> simp [width]
  | cons z l ih =>
    obtain ⟨e,h⟩ := z
    simp only [shape_cons,legal,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨a,c⟩,b⟩,v⟩ := ok
    have t := ih v (fun _ _ u => r _ _ (List.mem_cons_of_mem _ u))
    have fix := r e h (List.mem_cons_self ..)
    have left := Arc.run a fix
    have dis : ∀ i < 2*h+1, ∀ j ≤ width l, e.draw h i ≠ paint l j := by
      intro i hi j hj
      rcases hj.eq_or_lt with rfl|u
      · rw [end_paint]
        exact Clear.ne (Arc.inside a fix hi)
      obtain ⟨A,ha,pa⟩ := e.contained h hi fix
      obtain ⟨B,hb,pb⟩ := t.cover j u
      exact Box.ne (List.all_eq_true.mp (List.all_eq_true.mp b A ha) B hb) pa pb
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
      rw [paint_tail _ _ _ (by omega),paint_tail _ _ _ (by omega),
        show i+1-(2*h+1) = i-(2*h+1)+1 by omega]
      exact t.run.step _ (by omega)
    · intro i hi
      rw [width] at hi
      simp only [paint]
      split
      · exact Arc.inside a fix (by omega)
      exact t.inside _ (by omega)
    intro i hi
    rw [width] at hi
    simp only [paint,shape_cons,region,List.flatMap_cons]
    split
    · obtain ⟨A,u,s⟩ := e.contained h (show i < _ by omega) fix
      exact ⟨A,List.mem_append_left _ u,s⟩
    obtain ⟨A,u,s⟩ := t.cover (i-(2*h+1)) (by omega)
    exact ⟨A,List.mem_append_right _ u,s⟩

end CubicHP.Ratio.Elastic
