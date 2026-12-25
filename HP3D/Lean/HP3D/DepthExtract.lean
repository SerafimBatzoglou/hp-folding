module

public import HP3D.DepthAssembly

/-! Parse the true polar gaps as well as the run lengths. An unconsumed tail stays before the next polar gap, so every join ends positively. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

def sequenceOf (j : ℕ) (a : Gaps) := (sizes 1 a).filterMap (pick j)
def Parsed (j : ℕ) (a : Gaps) :=
  ∃ (s : Row (key j).k) (u v : Gaps), s.blocks=sequenceOf j a ∧ a=u++s.word++v ∧
    (u=[] ∨ Ends u)

theorem Ends.prefix {a : Gaps} (h : Ends a) (v : Gaps) : Ends (v++a) := by
  obtain ⟨t,d,rfl,e⟩ := h
  exact ⟨v++t,d,(List.append_assoc ..).symm,e⟩

theorem Ends.insert {a : Gaps} (h : a=[] ∨ Ends a) {d : ℕ} (p : 0 < d) :
    Ends (d::a) := by
  rcases h with rfl|h
  · exact ⟨[],d,rfl,p⟩
  exact h.prefix [d]

theorem portion {j m : ℕ} {b : Block (key j).k} (f : pick j m=some b) :
    ∃ t, solid m = solid b.count ++ t := by
  have e := spec j m
  rw [f,CoversPrice] at e
  have := b.lengths
  exact ⟨List.replicate (m-b.count) 0,by
    rw [solid,solid,← List.replicate_add,show b.count-1+(m-b.count)=m-1 by omega]⟩

theorem parse (j : ℕ) (a : Gaps) : sequenceOf j a=[] ∨ Parsed j a := by
  induction a using Parse.by_runs with
  | last m h =>
    cases e : pick j m with
    | none => left; simp [sequenceOf,Parse.single h,e]
    | some b =>
      obtain ⟨t,f⟩ := portion e
      exact .inr ⟨.last b,[],t,by simp [Row.blocks,sequenceOf,Parse.single h,e],f,.inl rfl⟩
  | more m d a h p ih =>
    have y : sequenceOf j (solid m ++ d::a) =
        (pick j m).toList ++ sequenceOf j a := by
      cases e : pick j m <;> simp [sequenceOf,Parse.more h p,e]
    cases e : pick j m with
    | none =>
      simp only [e,Option.toList_none,List.nil_append] at y
      rcases ih with l|⟨s,u,v,g,w,t⟩
      · exact .inl (y.trans l)
      exact .inr ⟨s,solid m++d::u,v,g.trans y.symm,by rw [w]; simp,
        .inr ((Ends.insert t p).prefix _)⟩
    | some b =>
      simp only [e,Option.toList_some,List.singleton_append] at y
      obtain ⟨r,z⟩ := portion e
      rcases ih with l|⟨s,u,v,g,w,t⟩
      · exact .inr ⟨.last b,[],r++d::a,by rw [Row.blocks,y,l],by rw [z,Row.word]; simp,.inl rfl⟩
      exact .inr ⟨.cons b (r++d::u) ((Ends.insert t p).prefix _) s,[],v,
        by rw [Row.blocks,y,g],by rw [z,w,Row.word]; simp,.inl rfl⟩

end

end HP3D.Profile.Runs.Depth
