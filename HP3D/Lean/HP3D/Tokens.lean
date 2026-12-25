module

public import HP3D.SlideAll

/-! Normalize both sheet faces so that columns increase in repair
order and levels increase toward the next target row. A token is
an indivisible region, including a station, one tip or the tail
of a ray. Two pieces can share a column without sharing a token. -/
@[expose] public section
namespace HP3D.Lower.Patch
open Grid FccHP Finset
open scoped Classical
noncomputable section

abbrev Pos := ℤ × ℤ
inductive Tier | center | base | top deriving DecidableEq
abbrev Token := Pos × Tier
open Tier

def axis (y x : ℤ) := if y = 0 then x else -x
def valid (y : ℤ) := y = 0 ∨ y = 1
def point (y : ℤ) (p : Pos) := pt (axis y p.1) y (axis y p.2)
def knob (y : ℤ) (p : Pos) := tip (axis y p.1) y (axis y p.2)
def column (y : ℤ) (p : Pos) := slot (axis y p.1) y (axis y p.2)
def rest (y : ℤ) (p : Pos) := column y p \ {knob y p}

def land (y : ℤ) (t : Token) : Set Cell := match t.2 with
  | center => {point y t.1}
  | base => {knob y t.1}
  | top => rest y t.1

def offset (p : Pos) (t : Token) : Token := (p+t.1,t.2)

def rent (y : ℤ) (p : Pos) (l : List Token) :=
  {a | ∃ t ∈ l, a ∈ land y (offset p t)}

def full (p : Pos) : List Token := [(p,base),(p,top)]

variable {y z : ℤ} {p q : Pos} {t u : Token} {c : Cell}
@[simp] theorem axis_twice (y x : ℤ) : axis y (axis y x) = x := by
  unfold axis; split <;> simp

theorem axis_inj {a b : ℤ} (e : axis y a = axis y b) : a = b := by
  simpa using congrArg (axis y) e

theorem axis_plus (h : valid y) (x : ℤ) : axis y (x+1) = axis y x - side y := by
  rcases h with rfl|rfl <;> simp [axis,side]; omega

theorem axis_minus (h : valid y) (x : ℤ) : axis y (x + -1) = axis y x + side y := by
  rcases h with rfl|rfl <;> simp [axis,side]; omega

theorem center_eq (e : point y p = point z q) : y = z ∧ p = q := by
  have a : y = z := congrFun e 1
  subst z
  exact ⟨rfl,Prod.ext (axis_inj (congrFun e 0)) (axis_inj (congrFun e 2))⟩

theorem column_eq (h : c ∈ column y p) (g : c ∈ column z q) : y = z ∧ p = q := by
  obtain ⟨a,rfl,b⟩ := slot_unique h g
  exact ⟨rfl,Prod.ext (axis_inj a) (axis_inj b)⟩

theorem into (h : valid y) (e : c ∈ land y t) (l : t.2 ≠ center) :
    c ∈ column y t.1 := by
  rcases t with ⟨p,_|_|_⟩
  · exact (l rfl).elim
  · have g : c = knob y p := e
    rw [g]; exact tip_slot _ _ h
  exact (show c ∈ rest y p from e).1

theorem conflict (h : valid y) (g : valid z) (e : c ∈ land y t) (f : c ∈ land z u) :
    y = z ∧ t = u := by
  by_cases b : t.2 = center
  · have i : c = point y t.1 := by simpa [land,b] using e
    by_cases d : u.2 = center
    · have j : c = point z u.1 := by simpa [land,d] using f
      have a := center_eq (i.symm.trans j)
      exact ⟨a.1,Prod.ext a.2 (b.trans d.symm)⟩
    exact (slot_free _ _ _ _ _ _ h (i ▸ into g f d)).elim
  by_cases d : u.2 = center
  · have j : c = point z u.1 := by simpa [land,d] using f
    exact (slot_free _ _ _ _ _ _ g (j ▸ into h e b)).elim
  obtain ⟨rfl,w⟩ := column_eq (into h e b) (into g f d)
  refine ⟨rfl,Prod.ext w ?_⟩
  unfold land at e f
  rw [w] at e
  cases v : t.2 <;> cases k : u.2 <;> simp [v,k,rest] at e f b d ⊢
  all_goals grind

@[simp] theorem rent_append (y : ℤ) (p : Pos) (l m : List Token) :
    rent y p (l++m) = rent y p l ∪ rent y p m := by
  ext c
  simp [rent,or_and_right,exists_or]

@[simp] theorem rent_one (y : ℤ) (p q : Pos) (t : Tier) :
    rent y p [(q,t)] = land y (p+q,t) := by ext; simp [rent,offset]

theorem rent_full (h : valid y) (p q : Pos) :
    rent y p (full q) = column y (p+q) := by
  have a : knob y (p+q) ∈ column y (p+q) := tip_slot _ _ h
  change rent y p ([(q,base)] ++ [(q,top)]) = _
  rw [rent_append,rent_one,rent_one]
  ext c
  simp [land,rest]
  grind

theorem top_covers (h : valid y) (p : Pos) :
    highSlot (axis y p.1) y (axis y p.2) ⊆ rest y p := by
  intro c b
  exact ⟨highSlot_sub _ _ h b,fun e => highSlot_clear _ _ h (e ▸ b)⟩

end
end HP3D.Lower.Patch
