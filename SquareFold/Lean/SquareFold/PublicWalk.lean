module

public import SquareFold.BinaryStatement

/-! Independent description of the output, using just the four
coordinate differences of a square walk. -/
@[expose] public section
namespace SquareFold.Public
open SquareHP CubicHP.Machine
variable {n : ℕ} {w : Word}

/-- The four codewords are 000 (east), 001 (west), 010 (north),
and 011 (south). Each is written from left to right. -/
def code (step : ℤ × ℤ) : List Bool :=
  if step.1 = 0 then [false,true,decide (step.2 < 0)]
  else [false,false,decide (step.1 < 0)]

def differences (p : Fin n → ℤ × ℤ) : List (ℤ × ℤ) :=
  List.ofFn fun i : Fin (n-1) => p ⟨i.val+1,by omega⟩ - p ⟨i.val,by omega⟩

def instructions (p : Fin n → ℤ × ℤ) := (differences p).flatMap code

open CubicHP.Direction

theorem step_code {a b c : Fin 2} {u : CubicHP.Site}
    (h : axis a b c = some u) (z : u.2.2 = 0) :
    [finTwoEquiv a,finTwoEquiv b,finTwoEquiv c] = code (Binary.project u) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [axis] at h <;>
    subst u <;> first | rfl | norm_num at z

theorem parsed_code {x : CubicHP.BinarySource.Candidate} {ds : List CubicHP.Site}
    (ok : parse x = some ds) (flat : ∀ u ∈ ds, u.2.2 = 0) :
    binary x = (ds.map Binary.project).flatMap code := by
  induction x using parse.induct generalizing ds with
  | case1 => simp [parse] at ok; subst ds; rfl
  | case2 a b c xs ih =>
    cases e : axis a b c <;> cases q : parse xs <;> simp [parse,e,q] at ok
    subst ds
    simp only [List.forall_mem_cons] at flat
    rw [List.map_cons,List.flatMap_cons,← step_code e flat.1,← ih q flat.2]
    rfl
  | case3 => simp [parse] at ok

theorem decoded {x : CubicHP.BinarySource.Candidate} {g : CubicHP.Fold (Binary.liftWord w)}
    (h : CubicHP.Direction.decode _ x = some g) :
    ∃ ds, parse x = some ds ∧ ds.length = w.length-1 ∧
      ∀ i : Fin w.length, g.pos (Binary.ix w i) = coordinate ds i.val := by
  cases e : parse x with
  | none => simp [CubicHP.Direction.decode,e] at h
  | some ds =>
    refine ⟨ds,rfl,?_⟩
    simp only [CubicHP.Direction.decode,e,Option.bind_eq_bind,Option.bind_some] at h
    split at h <;> try contradiction
    rename_i size
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact ⟨by simpa using size,fun _ => rfl⟩

theorem read_walk {f : Fold w} {x : CubicHP.BinarySource.Candidate}
    (ok : Binary.decode w x = some f) :
    binary x = instructions f.pos ∧ ∀ i : Fin w.length, i.val = 0 → f.pos i = (0,0) := by
  obtain ⟨g,h,flat,rfl⟩ := Binary.success ok
  obtain ⟨ds,parsed,len,pos⟩ := decoded h
  have step (i : ℕ) (hi : i < ds.length) :
      g.pos (Binary.ix w ⟨i+1,by omega⟩) - g.pos (Binary.ix w ⟨i,by omega⟩) = ds[i] := by
    rw [pos,pos]
    change (ds.take (i+1)).sum - (ds.take i).sum = _
    rw [← List.take_append_getElem hi,List.sum_append,List.sum_singleton]
    abel
  have z : ∀ u ∈ ds, u.2.2 = 0 := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hu
    rw [← step i hi,Prod.snd_sub,Prod.snd_sub,flat,flat,sub_zero]
  constructor
  · have eq : ds.map Binary.project = differences (Binary.lower g flat).pos := by
      apply List.ext_getElem
      · simp [differences,len]
      intro i hi _
      have le : i < ds.length := by simpa using hi
      simp only [List.getElem_map,differences,List.getElem_ofFn]
      rw [← step i le]
      rfl
    exact (parsed_code parsed z).trans (congrArg (List.flatMap code) eq)
  intro i hi
  change Binary.project (g.pos (Binary.ix w i)) = _
  rw [pos,hi]
  rfl

end SquareFold.Public
