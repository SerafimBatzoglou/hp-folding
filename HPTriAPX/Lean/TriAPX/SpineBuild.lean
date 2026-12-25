module
public import TriAPX.Spine

/-! Assemble the whole alternating path, retaining every visit trace. -/
@[expose] public section
namespace TriAPX.Spine
variable {n i : ℕ}
namespace Part
variable {S : Spine n} {h : i < n} (P : S.Part i h) (t : i+1 < n)

theorem before : P.path.Meets (S.cut (i+1) (by omega) t) := by
  have e := (S.ends (i+1) (by omega) t).1
  refine ⟨P.finish.trans e.symm,?_⟩
  intro z m l
  rcases P.cover z m with ⟨j,u,q,s⟩|⟨j,a,b,q,s⟩
  · rcases S.touch (i+1) j (by omega) t u z l s with ⟨_,d⟩|⟨d,_⟩
    · exact d.trans (e.trans P.finish.symm)
    omega
  have := S.cuts (i+1) j (by omega) t a b z l s
  omega

def extended := P.path.append (S.cut (i+1) (by omega) t) (P.before t)

theorem after : (P.extended t).Meets (S.piece (i+1) t) := by
  unfold extended
  refine ⟨(Route.append_finish ..).trans (S.ends (i+1) (by omega) t).2,?_⟩
  intro z m l
  rw [Route.append_finish]
  rw [Route.append_visits] at m
  rcases m with m|m
  · rcases P.cover z m with ⟨j,u,q,s⟩|⟨j,a,b,q,s⟩
    · have := S.pieces j (i+1) u t z s l
      omega
    have := S.touch j (i+1) a b t z s l
    rcases this with ⟨e,_⟩|⟨e,_⟩ <;> omega
  rcases S.touch (i+1) (i+1) (by omega) t t z m l with ⟨e,_⟩|⟨_,e⟩
  · omega
  exact e

theorem extent : (P.extended t).len = S.clock (i+1) t := by
  change P.path.len + _ = _
  rw [P.len]
  rfl

theorem room {j : ℕ} (u : j < n) (e : j ≤ i) {x : ℤ} (r : x ≤ (S.piece j u).len) :
    S.clock j u+x ≤ P.path.len := by
  rw [P.len]
  rcases eq_or_lt_of_le e with q|q
  · subst j; omega
  have := S.order u h q
  have := (S.piece i h).nonneg
  omega

def more : S.Part (i+1) t where
  path := (P.extended t).append _ (P.after t)
  start := by rw [Route.append_start,extended,Route.append_start,P.start]
  finish := Route.append_finish ..
  len := congrArg (· + (S.piece (i+1) t).len) (P.extent t)
  trace j u e x l r := by
    rcases eq_or_lt_of_le e with q|q
    · subst j
      rw [← P.extent t]
      exact Route.later _ _ _ l
    have w := P.room u (by omega) r
    have g : S.clock j u+x ≤ (P.extended t).len := by
      change _ ≤ P.path.len + (S.cut (i+1) (by omega) t).len
      have := (S.cut (i+1) (by omega) t).nonneg
      omega
    rw [Route.earlier _ _ _ g,extended,Route.earlier _ _ _ w]
    exact P.trace j u (by omega) x l r
  cover z m := by
    rw [Route.append_visits,extended,Route.append_visits] at m
    rcases m with (m|m)|m
    · rcases P.cover z m with ⟨j,u,q,s⟩|⟨j,a,b,q,s⟩
      · exact .inl ⟨j,u,by omega,s⟩
      exact .inr ⟨j,a,b,by omega,s⟩
    · exact .inr ⟨i+1,by omega,t,le_rfl,m⟩
    exact .inl ⟨i+1,t,le_rfl,m⟩
end Part

variable (S : Spine n)

def build : (i : ℕ) → (t : i < n) → S.Part i t
  | 0, _ => S.initial
  | i+1, t => (build i (by omega)).more t

def all := S.build (n-1) (by have := S.nonempty; omega)

end TriAPX.Spine
