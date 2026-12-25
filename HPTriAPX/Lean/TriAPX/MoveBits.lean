module

public import TriAPX.MachineTransfer

/-! Adapted from the pinned CubicHP.DirectionBits for triangular steps.
Three bits per unit direction, with strict rejection of invalid or incomplete triples. -/
@[expose] public section
namespace TriAPX.Binary

open CubicHP.BinarySource

def axis (a b c : CubicHP.Clause.Bit) : Option Site :=
  let s : ℤ := if c = 0 then 1 else -1
  if a = 0 then some (if b = 0 then (s,0) else (0,s))
  else if b = 0 then some (s,s) else none

def triple (u : Site) : Candidate :=
  if u.2 = 0 then [0,0,if u.1 = 1 then 0 else 1]
  else if u.1 = 0 then [0,1,if u.2 = 1 then 0 else 1]
  else [1,0,if u.1 = 1 then 0 else 1]

def pack (ds : List Site) := ds.flatMap triple

def parse : Candidate → Option (List Site)
  | [] => some []
  | a::b::c::xs => do
    let u ← axis a b c
    let ds ← parse xs
    return u::ds
  | _ => none

theorem one (u : Site) (h : u ∈ dirs) (xs : Candidate) :
    parse (triple u ++ xs) = (parse xs).map (u :: ·) := by
  simp [dirs] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    cases e : parse xs <;> simp [triple,parse,axis,e]

theorem roundtrip (ds : List Site) (h : ∀ u ∈ ds, u ∈ dirs) : parse (pack ds) = some ds := by
  induction ds with
  | nil => rfl
  | cons a t ih =>
    change parse (triple a ++ pack t) = _
    rw [one _ (h _ (by simp)),ih (fun u m => h u (by simp [m]))]
    rfl

theorem length_pack (ds : List Site) : (pack ds).length = 3*ds.length := by
  induction ds with
  | nil => rfl
  | cons a t ih =>
    have l : (triple a).length = 3 := by unfold triple; split_ifs <;> rfl
    change (triple a ++ pack t).length = _
    rw [List.length_append,l,ih,List.length_cons]
    omega

theorem length_parse {xs : Candidate} {ds : List Site} (h : parse xs = some ds) :
    xs.length = 3 * ds.length := by
  induction xs using parse.induct generalizing ds with
  | case1 => simp [parse] at h; subst ds; rfl
  | case2 a b c xs ih =>
    cases e : axis a b c <;> cases q : parse xs <;> simp [parse,e,q] at h
    subst ds
    simp only [List.length_cons]
    have := ih q
    omega
  | case3 => simp [parse] at h

end TriAPX.Binary
