module

public import FccHP.TorusIncidence

/-! Two rim slots for each part and starting color. A slot specifies
a down origin and a direction. The starting point recovers the part. -/
@[expose] public section
namespace FccHP.Torus
variable {p q u v x y z : Point} {s t : Side}
variable {n m : ℕ} {M : Scheme n m} {i j : Fin m}
  {a b c : Node n m} {e : Arc n m}
variable {F H : Face n m}

def baseX (r : Side) : Coord := ⟨6*r.val,by omega⟩

def slot (r d : Side) (b : Bool) : Point × Side :=
  let k := baseX r
  if d = 0 then
    if b then ((k,1),0) else ((k,17),2)
  else if d = 1 then
    if b then ((pred k,1),1) else ((succ k,17),2)
  else if b then ((succ k,0),0) else ((pred k,0),1)

def shade (w : Point × Side) := tone (dart w.1 w.2).1
def sitePart (w : Point × Side) := part (dart w.1 w.2).1

theorem slot_facts (r d : Side) (b : Bool) :
    rim (slot r d b).1 (slot r d b).2 ∧
    sitePart (slot r d b) = r ∧ shade (slot r d b) = d := by
  fin_cases r <;> fin_cases d <;> cases b <;> unfold rim <;>
    unfold down up <;> decide

theorem slot_inj {r d : Side} {f h : Bool} (e : slot r d f = slot r d h) : f = h := by
  fin_cases r <;> fin_cases d <;> cases f <;> cases h <;> revert e <;> decide

theorem slot_exists (a : rim p s) : ∃ r d b, (p,s) = slot r d b := by
  fin_cases s
  · change rim p 0 at a
    rcases (rim_diagonal p).mp a with l|l
    · have k : p.1 = succ (baseX (part p)) := by simp only [baseX,part,succ,Fin.ext_iff]; omega
      exact ⟨part p,2,true,Prod.ext (Prod.ext k (Fin.ext l.2)) rfl⟩
    · have k : p.1 = baseX (part p) := by simp only [baseX,part,Fin.ext_iff]; omega
      exact ⟨part p,0,true,Prod.ext (Prod.ext k (Fin.ext l.2)) rfl⟩
  · have l := (rim_vertical p).mp a
    have k : p.1 = pred (baseX (part (east p))) := by
      simp only [part,baseX,pred,succ,east,Fin.ext_iff]
      omega
    by_cases b : p.2.val = 1
    · exact ⟨part (east p),1,true,Prod.ext (Prod.ext k (Fin.ext b)) rfl⟩
    · exact ⟨part (east p),2,false,Prod.ext (Prod.ext k (Fin.ext (by change p.2.val = 0;omega))) rfl⟩
  · have l := (rim_horizontal p).mp a
    have y : p.2 = 17 := Fin.ext l.2
    by_cases b : p.1.val%6 = 0
    · have k : p.1 = baseX (part p) := by simp only [baseX,part,Fin.ext_iff]; omega
      exact ⟨part p,0,false,Prod.ext (Prod.ext k y) rfl⟩
    · have k : p.1 = succ (baseX (part p)) := by simp only [baseX,part,succ,Fin.ext_iff]; omega
      exact ⟨part p,1,false,Prod.ext (Prod.ext k y) rfl⟩

end FccHP.Torus
