module

public import HP3D.MarksMask

/-! Compile each flag to fixed masks. The compiled data contain no
operations on lattice coordinates when evaluated on a new star. -/
@[expose] public section
namespace HP3D.Mask
open FccHP Upper

def octants : List Trio :=
  signs.flatMap fun i => signs.flatMap fun j => signs.map fun k =>
    ⟨(i,j,0),(i,0,k),(0,j,k)⟩

def orderings (t : Trio) := orders t.p t.q t.r

theorem expand : triples = octants.flatMap orderings := by decide +kernel

abbrev Req := ℕ × ℕ
abbrev Row := ℕ × ℕ × ℕ × ℕ × Req × Req × Req × Req × Req × Req

def req (d : Site) (s : Finset Site) : Req :=
  if d ∈ s then (0,1) else (code (visible d),code (pattern d s))

def accepts (r : Req) (o : ℕ) := o &&& r.1 == r.2

def row (t : Trio) : Row :=
  (code (faceSet t),code (crown t.p),code (crown t.q),code (crown t.r),
    req t.step (faceSet t),req t.step (crown t.p),req t.step (crown t.q),req t.step (crown t.r),
    req (t.q-t.r) (crown t.p),req (t.p-t.r) (crown t.q))

def merit (r : Row) (o : ℕ) :=
  let (a,b,c,d,w,x,y,z,i,j) := r
  let k := o == a || o == b || o == c || o == d
  let e := !k && (accepts w o || accepts x o || accepts y o || accepts z o)
  let s := (!(o == b) && accepts i o) || (!(o == c) && accepts j o)
  (if k then 1 else 0) + 9*(if e then 1 else 0) + 45*(if s then 1 else 0)

theorem req_spec (d : Site) (s : Finset Site) (o : ℕ) :
    accepts (req d s) o = incoming o d s := by
  by_cases a : d ∈ s <;> simp [accepts,req,incoming,a]

theorem merit_spec (t : Trio) (o : ℕ) :
    merit (row t) o = (if keep t o then 1 else 0) + 9*(if ends t o then 1 else 0) +
      45*(if place t o then 1 else 0) := by
  simp only [row,merit,req_spec]
  rfl

theorem weighted {α : Type} (ts : List α) (g : α → ℕ) (c : ℕ) :
    (ts.map fun t => c*g t).sum = c*(ts.map g).sum := by
  induction ts <;> simp_all [Nat.mul_add]

theorem plus_of_rows (rs : List Row) (e : rs = triples.map row) (o : ℕ) :
    plus o = 19*count o + (rs.map (merit · o)).sum := by
  simp only [e,List.map_map,Function.comp_def,merit_spec,List.sum_map_add,weighted,plus,tally,
    Nat.add_assoc]

theorem minus_of_rows (rs : List Row) (e : rs = triples.map row) (o : ℕ) :
    minus o = 11*(rs.map fun r => if o == r.2.1 then 1 else 0).sum := by
  rw [e,List.map_map]
  rfl

def group (n : ℕ) := ((octants.drop n).take 1).flatMap orderings

end HP3D.Mask
