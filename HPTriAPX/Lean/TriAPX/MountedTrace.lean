module
public import TriAPX.MountedClear

/-! Read the subword of an assembled visit at its exact time. -/
@[expose] public section
namespace TriAPX.Slots.Mount
variable {k r : ℕ} {T : ℤ} (A : Mount k T r) (b : Bool)

def endpoint (k : ℕ) (T : ℤ) (r : ℕ) (b o : Bool) : Site :=
  (site k T r (port (small k r) b o),0)

theorem endpoints : (A.draw b).start = endpoint k T r b false ∧
    (A.draw b).finish = endpoint k T r b true := by
  rw [draw,Route.append_start,Route.append_finish,part,Route.append_start,Route.reverse_start,
    Fan.finish,Fan.finish]
  exact ⟨rfl,rfl⟩

theorem bottom {z : Site} (a : (A.draw b).visits z) (h : z.2 = 0) :
    ∃ o, z = endpoint k T r b o := by
  have := A.high
  have := A.scale
  obtain ⟨o,e⟩ := (A.footprint a).2.2.2.2 (by omega)
  exact ⟨o,Prod.ext e h⟩

def margin (o : Bool) := (A.link b o).route.len + (Exit.leg A.label.le (small k r) b o).len

theorem margin_pos (o : Bool) : 0 < A.margin b o := by
  have v := (Exit.leg A.label.le (small k r) b o).nonneg
  have u := (A.link b o).up
  have p := (A.link b o).down
  have q := (A.link b o).right
  unfold margin
  simp only [Fan.route]
  omega

theorem length :
    (A.draw b).len = A.margin b false + Strip.steps A.j + A.margin b true := by
  let p := Exit.leg A.label.le (small k r) b false
  let q := Exit.leg A.label.le (small k r) b true
  change (A.link b false).route.len+(p.len+Strip.steps A.j+q.len)+(A.link b true).route.len =
    (A.link b false).route.len+p.len+Strip.steps A.j+((A.link b true).route.len+q.len)
  omega

theorem trace {i : ℤ} (l : 0 ≤ i) (v : i ≤ Strip.steps A.j) :
    (A.draw b).atTime (A.margin b false+i) =
      Strip.walk A.j b (small k r) i + A.shift := by
  let p := Exit.leg A.label.le (small k r) b false
  let q := Exit.leg A.label.le (small k r) b true
  have t : p.len+i ≤ (A.inner b).len := by
    change p.len+i ≤ p.len+Strip.steps A.j+q.len
    have := q.nonneg
    omega
  rw [margin,add_assoc,draw,Route.earlier]
  · exact (Route.later _ _ (A.meet b) (add_nonneg p.nonneg l)).trans
      (congrArg (· + A.shift) (Exit.trace A.label.le (small k r) b l v))
  exact add_le_add le_rfl t

end TriAPX.Slots.Mount
