module

public import CubicHP.IntervalOffers

/-! Executable catalogue for the physical row optimizer. The low tags
refer to the eight special clauses of Offer, in declaration order.
All other tags are the original fixed rule numbers. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Opt
open Bands (weightOf)

structure Pattern where
  tag : ℕ
  fee : ℕ
  tests : List (ℕ → Bool)
  wait : Bool

def short (x : ℕ) : Bool := x == 0 || x == 1

def reset : Stream → Bool
  | [] => false
  | x::xs => if short x then xs.isEmpty else reset xs

def scan (wait : Bool) : List (ℕ → Bool) → Stream → Bool
  | [], xs => if wait then reset xs else xs.isEmpty
  | _::_, [] => false
  | t::ts, x::xs => t x && scan wait ts xs

def valid (p : Pattern) := scan p.wait p.tests

def hit (m x : ℕ) := m == star || m.testBit (base x)
def fixed (z : ℕ × ℕ) : Pattern := ⟨z.1,z.2,(masks z.1).map hit,false⟩

def anyLetter (_ : ℕ) := true
def three (x : ℕ) := [3,13].contains x

def special (l h : Bool) : List Pattern :=
  [⟨1, weightOf .u35 l h, [fun x => [4,5,15].contains x], true⟩,
   ⟨2, weightOf .plain15 l h, [(· == 2),anyLetter], true⟩,
   ⟨3, weightOf .u70 l h, [anyLetter,three,fun x => !(short x)], true⟩,
   ⟨4, weightOf .u70 l h, [three,short], false⟩,
   ⟨5, weightOf .plain15 l h, [(· == 10),(· == 2),anyLetter], false⟩,
   ⟨6, weightOf .u70 l h, [(· == 10),fun x => [7,17].contains x,(· == 1)], false⟩,
   ⟨7, weightOf .plain15 l h, [(· == 2),(· == 0),(· == 2),anyLetter], false⟩,
   ⟨8, weightOf .u50 l h, [three,(· == 10),three,anyLetter], false⟩]

def catalogue (l h : Bool) : List Pattern :=
  special l h ++ ((book l h).filter fun z => regular (masks z.1)).map fixed

variable {x n k : ℕ} {l h : Bool} {s : Stream} {p : Pattern}

theorem short_iff : short x ↔ Short x := by simp [short,Short]

theorem reset_iff : reset s ↔ Reset s := by
  induction s with
  | nil => constructor <;> intro e <;> cases e
  | cons a s ih =>
    rw [reset]
    split
    next h =>
      constructor
      · intro e
        obtain rfl := List.isEmpty_iff.mp e
        exact .now (short_iff.mp h)
      · intro e
        cases e with
        | now => rfl
        | later g _ => exact (g (short_iff.mp h)).elim
    next h =>
      rw [ih]
      constructor
      · exact Reset.later (mt short_iff.mpr h)
      · intro e
        cases e with
        | now g => exact (h (short_iff.mpr g)).elim
        | later _ r => exact r

theorem scan_hit (ms : Stream) : scan false (ms.map hit) s ↔ Match ms s := by
  induction ms generalizing s with
  | nil =>
    cases s <;> constructor <;> intro e <;> first | exact .nil | rfl | cases e
  | cons m ms ih =>
    cases s with
    | nil => constructor <;> intro e <;> cases e
    | cons a s =>
      simp only [List.map_cons, scan, Bool.and_eq_true, hit, Bool.or_eq_true, beq_iff_eq, ih]
      constructor
      · exact fun ⟨g,e⟩ => .cons g e
      · intro e; cases e with | cons g r => exact ⟨g,r⟩

theorem scan_cons {t : ℕ → Bool} {ts : List (ℕ → Bool)} {b : Bool}
    (e : scan b (t::ts) s) : ∃ a u, s = a::u ∧ t a ∧ scan b ts u := by
  cases s with
  | nil => cases e
  | cons a u => exact ⟨a,u,rfl,Bool.and_eq_true _ _ |>.mp e⟩

theorem fields (a : p ∈ catalogue l h) :
    p.tests ≠ [] ∧ 0 < p.tag ∧ p.fee ≤ 111 := by
  have all : (catalogue l h).all (fun q =>
      !q.tests.isEmpty && decide (0 < q.tag) && decide (q.fee ≤ 111)) := by
    cases l <;> cases h <;> decide +kernel
  have g := List.all_eq_true.mp all p a
  simpa [and_assoc] using g

theorem nonempty (a : p ∈ catalogue l h) (e : valid p s) : s ≠ [] := by
  intro h
  subst s
  have g := (fields a).1
  unfold valid at e
  cases t : p.tests with
  | nil => exact g t
  | cons => rw [t] at e; cases e

theorem sound (a : p ∈ catalogue l h) (e : valid p s) : Offer l h s p.fee := by
  rcases List.mem_append.mp a with a|a
  · simp only [special,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · obtain ⟨x,u,rfl,g,t⟩ := scan_cons e
      exact .lead (List.contains_iff_mem.mp g) (reset_iff.mp t)
    · obtain ⟨x,u,rfl,g,t⟩ := scan_cons e
      obtain ⟨y,v,rfl,_,t⟩ := scan_cons t
      obtain rfl := beq_iff_eq.mp g
      exact .join y (reset_iff.mp t)
    · obtain ⟨x,u,rfl,_,t⟩ := scan_cons e
      obtain ⟨y,v,rfl,g,t⟩ := scan_cons t
      obtain ⟨z,r,rfl,b,t⟩ := scan_cons t
      exact .delay x (List.contains_iff_mem.mp g) (by simpa [← short_iff] using b) (reset_iff.mp t)
    · obtain ⟨x,u,rfl,g,t⟩ := scan_cons e
      obtain ⟨y,v,rfl,b,t⟩ := scan_cons t
      obtain rfl := List.isEmpty_iff.mp (show v.isEmpty from t)
      exact .pad (List.contains_iff_mem.mp g) (short_iff.mp b)
    · obtain ⟨x,u,rfl,g,t⟩ := scan_cons e
      obtain ⟨y,v,rfl,b,t⟩ := scan_cons t
      obtain ⟨z,r,rfl,_,t⟩ := scan_cons t
      obtain rfl := List.isEmpty_iff.mp (show r.isEmpty from t)
      obtain rfl := beq_iff_eq.mp g
      obtain rfl := beq_iff_eq.mp b
      exact .padLong z
    · obtain ⟨x,u,rfl,g,t⟩ := scan_cons e
      obtain ⟨y,v,rfl,b,t⟩ := scan_cons t
      obtain ⟨z,r,rfl,c,t⟩ := scan_cons t
      obtain rfl := List.isEmpty_iff.mp (show r.isEmpty from t)
      obtain rfl := beq_iff_eq.mp g
      obtain rfl := beq_iff_eq.mp c
      exact .padSeven (List.contains_iff_mem.mp b)
    · obtain ⟨x,u,rfl,g,t⟩ := scan_cons e
      obtain ⟨y,v,rfl,b,t⟩ := scan_cons t
      obtain ⟨z,r,rfl,c,t⟩ := scan_cons t
      obtain ⟨w,q,rfl,_,t⟩ := scan_cons t
      obtain rfl := List.isEmpty_iff.mp (show q.isEmpty from t)
      obtain rfl := beq_iff_eq.mp g
      obtain rfl := beq_iff_eq.mp b
      obtain rfl := beq_iff_eq.mp c
      exact .across w
    · obtain ⟨x,u,rfl,g,t⟩ := scan_cons e
      obtain ⟨y,v,rfl,b,t⟩ := scan_cons t
      obtain ⟨z,r,rfl,c,t⟩ := scan_cons t
      obtain ⟨w,q,rfl,_,t⟩ := scan_cons t
      obtain rfl := List.isEmpty_iff.mp (show q.isEmpty from t)
      obtain rfl := beq_iff_eq.mp b
      exact .spaced w (List.contains_iff_mem.mp g) (List.contains_iff_mem.mp c)
  · obtain ⟨⟨k,n⟩,b,rfl⟩ := List.mem_map.mp a
    obtain ⟨m,g⟩ := List.mem_filter.mp b
    exact .fixed m g ((scan_hit _).mp e)

theorem complete (a : Offer l h s n) :
    ∃ p ∈ catalogue l h, valid p s ∧ p.fee = n := by
  cases a with
  | @fixed k n s m g e =>
    refine ⟨fixed (k,n),List.mem_append_right _ (List.mem_map.mpr
      ⟨(k,n),List.mem_filter.mpr ⟨m,g⟩,rfl⟩),(scan_hit _).mpr e,rfl⟩
  | lead g e =>
    simp only [catalogue,List.mem_append,special,List.mem_cons]
    refine ⟨_,.inl (.inl rfl),?_,rfl⟩
    simp [valid, scan, g, reset_iff, e]
  | join y e =>
    simp only [catalogue,List.mem_append,special,List.mem_cons]
    refine ⟨_,.inl (.inr (.inl rfl)),?_,rfl⟩
    simp [valid, scan, anyLetter, reset_iff, e]
  | delay a g b e =>
    simp only [catalogue,List.mem_append,special,List.mem_cons]
    refine ⟨_,.inl (.inr (.inr (.inl rfl))),?_,rfl⟩
    simp [valid, scan, anyLetter, three, g, reset_iff, e]
    exact Bool.eq_false_iff.mpr (mt short_iff.mp b)
  | pad g b =>
    simp only [catalogue,List.mem_append,special,List.mem_cons]
    refine ⟨_,.inl (.inr (.inr (.inr (.inl rfl)))),?_,rfl⟩
    simp [valid, scan, three, g, short_iff, b]
  | padLong y =>
    simp only [catalogue,List.mem_append,special,List.mem_cons]
    refine ⟨_,.inl (.inr (.inr (.inr (.inr (.inl rfl))))),?_,rfl⟩
    rfl
  | padSeven g =>
    simp only [catalogue,List.mem_append,special,List.mem_cons]
    refine ⟨_,.inl (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))),?_,rfl⟩
    simp [valid, scan, g]
  | across y =>
    simp only [catalogue,List.mem_append,special,List.mem_cons]
    refine ⟨_,.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))),?_,rfl⟩
    rfl
  | spaced y g b =>
    simp only [catalogue,List.mem_append,special,List.mem_cons]
    refine ⟨_,.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))),?_,rfl⟩
    simp [valid, scan, three, anyLetter, g, b]

theorem offer_nonempty (e : Offer l h s n) : s ≠ [] := by
  obtain ⟨_,a,t,_⟩ := complete e
  exact nonempty a t

end CubicHP.Ratio.Frontier.Interval.Opt
