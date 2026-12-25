module
public import Ratio.Policy

/-! Extract one finite choice for every combination of physical state,
flag and suffix type. Proof obligations are vacuous at missing entries. -/
@[expose] public section
namespace Ratio.Profiles

variable {ι α σ : Type} {G : Graph ι} {F : Graph σ}
  (P : Profiles G α) (L : Graph.Lift F G) (M : F.Physical)

def Responds (i : σ) (k : Flag) (x : α) (t : σ × Move) :=
  ∀ z, P.value (P.extend k x) (L.cls i) = some z →
    ∃ v y, (M.frame i).Step (M.frame t.1) k t.2 v ∧
      P.value x (L.cls t.1) = some y ∧
      z + 5 * price k (P.positive x) ≤ 14 * (v : ℤ) + y

theorem response (cert : P.Universal) (i : σ) (k : Flag) (x : α) :
    ∃ t, P.Responds L M i k x t := by
  cases h : P.value (P.extend k x) (L.cls i) with
  | none =>
    exact ⟨(i,⟨0,0,0,0⟩),fun _ e => by rw [h] at e; contradiction⟩
  | some z =>
    obtain ⟨j,v,y,e,u,pay⟩ := cert.check k x _ z h
    obtain ⟨b,cl,step⟩ := L.step _ k j v e
    obtain ⟨m,hStep⟩ := M.step _ _ _ _ step
    refine ⟨(b,m),fun z' eq => ⟨v,y,hStep,?_,?_⟩⟩
    · change P.value x (L.cls b) = some y
      rw [cl,u]
    · have : z = z' := Option.some.inj (h.symm.trans eq)
      subst z'
      exact pay

noncomputable def policy (cert : P.Universal) : Policy α σ where
  node := P.node
  push := P.extend
  law := fun _ _ => rfl
  first := M.first
  start := F.start
  act i k x := Classical.choose (P.response L M cert i k x)
  last := M.last

theorem follow (cert : P.Universal) (w : Flags) (i : σ) (z : ℤ)
    (h : P.value (P.node w) (L.cls i) = some z) :
    let p := (P.policy L M cert).follow i w
    ∃ s, (M.frame i).Sequence w p.1 (M.last p.2) s ∧ z + 5 * budget w ≤ 14 * (s : ℤ) := by
  induction w generalizing i z with
  | nil =>
    obtain ⟨done,pay⟩ := P.empty _ z h
    exact ⟨0,.done (M.stop i (L.last _ done)),by simp [budget,pay]⟩
  | cons k w ih =>
    let t := (P.policy L M cert).act i k (P.node w)
    have step : P.Responds L M i k (P.node w) t :=
      Classical.choose_spec (P.response L M cert i k (P.node w))
    obtain ⟨v,y,hv,entry,pay⟩ := step z h
    obtain ⟨s,path,b⟩ := ih t.1 y entry
    refine ⟨v+s,.more hv path,?_⟩
    rw [P.node_tag] at pay
    rw [budget]
    omega

theorem selected (cert : P.Universal) (w : Flags) :
    ∃ s, ((P.policy L M cert).plan w).Valid w s ∧ Rate w s := by
  obtain ⟨z,entry,b⟩ := cert.initial (P.node w)
  rw [← L.start] at entry
  obtain ⟨s,path,pay⟩ := P.follow L M cert w F.start z entry
  exact ⟨s,⟨_,M.start,path⟩,by unfold Rate; omega⟩

end Ratio.Profiles
