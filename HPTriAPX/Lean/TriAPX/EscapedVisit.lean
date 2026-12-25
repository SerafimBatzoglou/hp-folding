module
public import TriAPX.SocketOrder

/-! The two full visits between the new exits on the line of height -2. -/
@[expose] public section
namespace TriAPX.Exit
open Strip Slots
variable {j : ℤ} (h : 0 ≤ j) (s b : Bool)

abbrev leg (o : Bool) :=
  escape (2*j+2) (by omega) s (corner s (port s b o))

theorem distinct {s b c t o : Bool} {z : Site} (x : (leg h s b t).visits z)
    (y : (leg h s c o).visits z) : b = c ∧ t = o := by
  have eq := separated x y
  have a := port_lt s b t
  have u := port_lt s c o
  apply port_inj s
  have e := congrArg (exitX (2*j+2) s) eq
  change outX _ _ _ = outX _ _ _ at e
  rcases lt_trichotomy (port s b t) (port s c o) with lt|r|gt
  · exact ((sorted (by omega) s lt u).ne e).elim
  · exact r
  exact ((sorted (by omega) s gt a).ne e.symm).elim

def half :=
  (leg h s b false).reverse.append (visit j h s b) (join_in h s b)

theorem closes : (half h s b).Meets (leg h s b true) := by
  unfold half
  constructor
  · rw [Route.append_finish]
    exact (join_out h s b).edge
  intro z x y
  rw [Route.append_visits,Route.reverse_visits] at x
  rw [Route.append_finish]
  rcases x with a|a
  · cases (distinct h a y).2
  exact (join_out h s b).overlap _ a y

def path :=
  (half h s b).append (leg h s b true) (closes h s b)

theorem trace {i : ℤ} (u : 0 ≤ i) (v : i ≤ steps j) :
    (path h s b).atTime ((leg h s b false).len+i) = walk j b s i := by
  rw [path,Route.earlier]
  · exact Route.later _ _ (join_in h s b) u
  exact add_le_add le_rfl v

theorem ends_at :
    (path h s b).start = (outX (2*j+2) s (port s b false),-2) ∧
    (path h s b).finish = (outX (2*j+2) s (port s b true),-2) := by
  rw [path,Route.append_start,Route.append_finish,half,Route.append_start,Route.reverse_start]
  exact ⟨ends ..,ends ..⟩

theorem contains {z : Site} (a : (path h s b).visits z) :
    (visit j h s b).visits z ∨ ∃ o, (leg h s b o).visits z := by
  rw [path,Route.append_visits,half,Route.append_visits,Route.reverse_visits] at a
  rcases a with (u|u)|u
  · exact Or.inr ⟨false,u⟩
  · exact Or.inl u
  exact Or.inr ⟨true,u⟩

theorem central {o : Bool} {z : Site} (a : (leg h s b o).visits z)
    (l : -1 ≤ z.1) (r : z.1 ≤ 2*j+2+1) (u : -1 ≤ z.2) (v : z.2 ≤ 2) :
    (visit j h s b).visits z := by
  have e := (leaves a l r u v).trans (socket h s b o).symm
  have t : 0 ≤ steps j := by unfold steps; omega
  exact ⟨if o then steps j else 0,by split <;> omega,
    show (if o then steps j else 0) ≤ steps j by split <;> omega,e.symm⟩

theorem disjoint {z : Site} (a : (path h s false).visits z) (d : (path h s true).visits z) :
    False := by
  have no : (visit j h s false).visits z → (visit j h s true).visits z → False := by
    rintro ⟨i,u,v,e⟩ ⟨k,x,y,f⟩
    exact apart s s h u v x y (e.trans f.symm)
  rcases contains h s false a with l|⟨_,l⟩ <;> rcases contains h s true d with r|⟨_,r⟩
  · exact no l r
  · obtain ⟨u,v,x,y⟩ := footprint l
    exact no l (central h s true r u v x y)
  · obtain ⟨u,v,x,y⟩ := footprint r
    exact no (central h s false l u v x y) r
  cases (distinct h l r).1

theorem rectangle {z : Site} (a : (path h s b).visits z) :
    -3 ≤ z.1 ∧ z.1 ≤ 2*j+7 ∧ -2 ≤ z.2 ∧ z.2 ≤ 4 ∧
    (z.2 = -2 → ∃ o, z.1 = outX (2*j+2) s (port s b o)) := by
  rcases contains h s b a with m|⟨o,m⟩
  · obtain ⟨x,y,u,v⟩ := footprint m
    exact ⟨by omega,by omega,by omega,by omega,by intro; exfalso; omega⟩
  obtain ⟨x,y,u,v,e⟩ := box m
  exact ⟨x,by omega,u,v,fun w => ⟨o,e w⟩⟩

theorem cost : (path h s b).len ≤ 8*j+52 := by
  have u : (leg h s b false).len ≤ 2*j+2+20 := length ..
  have v : (leg h s b true).len ≤ 2*j+2+20 := length ..
  change (leg h s b false).len + (4*j+8) + (leg h s b true).len ≤ 8*j+52
  omega

end TriAPX.Exit
