module
public import TriAPX.Mount

/-! Add the four fans to a translated strip. At the dividing height
the only common sites are the corresponding exits. -/
@[expose] public section
namespace TriAPX.Slots.Mount
variable {k r : ℕ} {T : ℤ} (A : Mount k T r) {z : Site} {b c o p : Bool}

def inner (b : Bool) := (Exit.path A.label.le (small k r) b).shift A.shift
def link (b o : Bool) := A.fan (port (small k r) b o) (port_lt ..)

theorem link_disjoint (a : (A.link b o).route.visits z) (d : (A.link c p).route.visits z) :
    b = c ∧ o = p := by
  apply port_inj (small k r)
  rcases lt_trichotomy (port (small k r) b o) (port (small k r) c p) with u|u|u
  · exact (A.fan_clear u (port_lt ..) a d).elim
  · exact u
  exact (A.fan_clear u (port_lt ..) d a).elim

theorem contact (m : (A.inner b).visits z) (n : (A.link c p).route.visits z) :
    b = c ∧ z = (A.link c p).route.start := by
  rw [inner,Route.shifted] at m
  obtain ⟨_,_,u,_,v⟩ := Exit.rectangle _ _ _ m
  have d := (A.link c p).sites n
  have a : z.2 ≤ level k T r-2 := d.top
  simp only [Prod.snd_sub,Prod.fst_sub] at u v
  have h : A.shift.2 = level k T r := rfl
  have ht : z.2 = level k T r-2 := by omega
  have e : z.1 = A.origin (port (small k r) c p) :=
    d.high (by rw [ht]; exact (A.link c p).down)
  obtain ⟨o,x⟩ := v (by omega)
  have y : z.1 = A.origin (port (small k r) b o) := by unfold origin; omega
  have first : b = c := by
    apply (port_inj (small k r) b o c p _).1
    rcases lt_trichotomy (port (small k r) b o) (port (small k r) c p) with t|t|t
    · have := A.increasing t (port_lt ..)
      omega
    · exact t
    have := A.increasing t (port_lt ..)
    omega
  rw [Fan.start]
  exact ⟨first,Prod.ext e ht⟩

theorem joins (b : Bool) :
    (A.inner b).start = (A.link b false).route.start ∧
    (A.inner b).finish = (A.link b true).route.start := by
  rw [Fan.start,Fan.start]
  obtain ⟨u,v⟩ := Exit.ends_at A.label.le (small k r) b
  change (Exit.path A.label.le (small k r) b).start + A.shift = _ ∧
    (Exit.path A.label.le (small k r) b).finish + A.shift = _
  rw [u,v]
  simp only [link,fan,origin,shift,Prod.mk_add_mk,Prod.mk.injEq]
  omega

theorem meet (b : Bool) : (A.link b false).route.reverse.Meets (A.inner b) := by
  constructor
  · rw [Route.reverse_finish,(A.joins b).1]
  intro x a d
  rw [Route.reverse_visits] at a
  rw [Route.reverse_finish]
  exact (A.contact d a).2

def part (b : Bool) := (A.link b false).route.reverse.append (A.inner b) (A.meet b)

theorem exit_meet (b : Bool) : (A.part b).Meets (A.link b true).route := by
  unfold part
  constructor
  · rw [Route.append_finish,(A.joins b).2]
  intro x a d
  rw [Route.append_visits,Route.reverse_visits] at a
  rw [Route.append_finish,(A.joins b).2]
  rcases a with a|a
  · cases (A.link_disjoint a d).2
  exact (A.contact a d).2

def draw (b : Bool) := (A.part b).append (A.link b true).route (A.exit_meet b)

theorem includes (m : (A.draw b).visits z) :
    (A.inner b).visits z ∨ ∃ o, (A.link b o).route.visits z := by
  rw [draw,Route.append_visits,part,Route.append_visits,Route.reverse_visits] at m
  rcases m with (m|m)|m
  · exact Or.inr ⟨false,m⟩
  · exact Or.inl m
  exact Or.inr ⟨true,m⟩

theorem disjoint (m : (A.draw false).visits z) (n : (A.draw true).visits z) : False := by
  rcases A.includes m with a|⟨_,a⟩ <;> rcases A.includes n with d|⟨_,d⟩
  · rw [inner,Route.shifted] at a d
    exact Exit.disjoint _ _ a d
  · cases (A.contact a d).1
  · cases (A.contact d a).1
  cases (A.link_disjoint a d).1

end TriAPX.Slots.Mount
