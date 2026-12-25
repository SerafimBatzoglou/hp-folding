module
public import TriAPX.Descent

/-! Return up the reserved sites, then finish along the top row. -/
@[expose] public section
namespace TriAPX.Sweep
variable (S : Sweep)

def returnAt (t : ℤ) : Site :=
  if t ≤ S.last then (S.lo (S.last-t),S.r-(S.last-t)) else (t-S.last,S.r)

def up : Route where
  len := S.last+S.a
  atTime := S.returnAt
  nonneg := add_nonneg S.last_ok.1 S.pos.le
  step t l h := by
    have := S.large
    unfold returnAt lo
    split_ifs <;> simp [Adj,dirs] <;> omega
  simple i u v j a b e := by
    have := S.large
    unfold returnAt lo at e
    split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega

theorem up_start : S.up.start = (S.lo S.last,S.r-S.last) := by
  simp [Route.start,up,returnAt,S.last_ok.1]

theorem up_finish : S.up.finish = (S.a,S.r) := by
  have := S.pos
  simp [Route.finish,up,returnAt,show ¬S.a ≤ 0 by omega]

theorem up_sites {z : Site} : S.up.visits z ↔
    (∃ j, 0 ≤ j ∧ j ≤ S.last ∧ z.2 = S.r-j ∧ z.1 = S.lo j) ∨
      (z.2 = S.r ∧ 0 < z.1 ∧ z.1 ≤ S.a) := by
  have := S.pos
  rcases z with ⟨x,y⟩
  simp only [Route.visits,up,returnAt]
  constructor
  · rintro ⟨t,l,r,e⟩
    split at e
    · have a := Prod.mk.inj e
      exact Or.inl ⟨S.last-t,by omega,by omega,a.2.symm,a.1.symm⟩
    have a := Prod.mk.inj e
    exact Or.inr ⟨a.2.symm,by omega,by omega⟩
  rintro (⟨j,u,v,w,h⟩|⟨e,u,v⟩)
  · refine ⟨S.last-j,by omega,by omega,?_⟩
    rw [ite_eq_left (by omega),sub_sub_cancel,w,h]
  have := S.last_ok
  refine ⟨S.last+x,by omega,by omega,?_⟩
  rw [ite_eq_right (by omega),add_sub_cancel_left,e]

theorem turn : S.down.path.Follows S.up := by
  constructor
  · rw [S.down_finish,S.up_start]
    simp [Adj,dirs]
  intro z h t
  obtain ⟨j,u,v,y,x,_⟩ := (S.down.sites z).mp h
  have g := S.endpoints u (v.trans_lt S.last_ok.2)
  rcases S.up_sites.mp t with ⟨k,_,_,p,q⟩|⟨p,_,q⟩
  · obtain rfl := show k = j by omega
    omega
  have := S.gap
  omega

def path := S.down.path.connect S.up S.turn

theorem path_ends : S.path.start = (S.c,S.r) ∧ S.path.finish = (S.a,S.r) := by
  rw [path,Route.connect_start,Route.connect_finish,S.down.start,S.up_finish]
  exact ⟨rfl,rfl⟩

theorem length : S.path.len = 3*S.r^2+2*S.r-(S.c-S.a) := by
  change S.down.path.len+1+(S.last+S.a) = _
  rw [S.down_length,last]
  omega

end TriAPX.Sweep
