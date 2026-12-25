module

public import HP3D.DepthHalf

/-! Control the omitted ends by the number of posts they emit when parsed separately. This bound is independent of run lengths. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

theorem leftover {j m : ℕ} {b : Block (key j).k} (e : pick j m=some b) :
    ∃ n, n ≤ 40 ∧ solid m=solid b.count++solid (n+1) := by
  have g := spec j m
  rw [e,CoversPrice] at g
  have := b.lengths
  refine ⟨m-b.count,?_,by
    rw [solid,solid,solid,← List.replicate_add,show b.count-1+(m-b.count+1-1)=m-1 by omega]⟩
  have := (Key.data (member j)).2.1
  by_cases c : b.c=0
  · have y : b.count=b.m := b.ok.consume.2.2 c
    omega
  have := b.ok.alone (by omega)
  have := b.close
  unfold Block.count Choice.used
  omega

def Trimmed (j : ℕ) (a : Gaps) :=
  ∃ (s : Row (key j).k) (u v : Gaps), s.blocks=sequenceOf j a ∧ a=u++s.word++v ∧
    (u=[] ∨ Ends u) ∧ (stream j u).length ≤ 1 ∧ (stream j v).length ≤ 41

theorem trim (j : ℕ) (a : Gaps) : sequenceOf j a=[] ∨ Trimmed j a := by
  have nil : (stream j []).length ≤ 1 := by simpa using stream_size j []
  induction a using Parse.by_runs with
  | last m h =>
    cases e : pick j m with
    | none => left; simp [sequenceOf,Parse.single h,e]
    | some b =>
      obtain ⟨n,d,f⟩ := leftover e
      exact .inr ⟨.last b,[],solid (n+1),by simp [Row.blocks,sequenceOf,Parse.single h,e],
        f,.inl rfl,nil,(stream_size _ _).trans (by simp [solid]; omega)⟩
  | more m d a h p ih =>
    have y : sequenceOf j (solid m ++ d::a) =
        (pick j m).toList ++ sequenceOf j a := by
      cases e : pick j m <;> simp [sequenceOf,Parse.more h p,e]
    cases e : pick j m with
    | none =>
      simp only [e,Option.toList_none,List.nil_append] at y
      rcases ih with l|⟨s,u,v,g,w,t,c,b⟩
      · exact .inl (y.trans l)
      refine .inr ⟨s,solid m++d::u,v,g.trans y.symm,by rw [w]; simp,
        .inr ((Ends.insert t p).prefix _),?_,b⟩
      simpa [stream,sequenceOf,Parse.more h p,e]
        using (show (stream j u).length ≤ 1 from c)
    | some b =>
      simp only [e,Option.toList_some,List.singleton_append] at y
      obtain ⟨n,r,z⟩ := leftover e
      rcases ih with l|⟨s,u,v,g,w,t,_,b'⟩
      · refine .inr ⟨.last b,[],solid (n+1)++d::a,by rw [Row.blocks,y,l],
          by rw [z,Row.word]; simp,.inl rfl,nil,?_⟩
        have e' : stream j a=[] := by simp [stream,l]
        rw [stream_eq,Parse.more (Nat.succ_pos n) p,List.flatMap_cons,← stream_eq,e',
          List.append_nil]
        exact (width_close _ _).2.2.trans (by omega)
      exact .inr ⟨.cons b (solid (n+1)++d::u) ((Ends.insert t p).prefix _) s,[],v,
        by rw [Row.blocks,y,g],by rw [z,w,Row.word]; simp,.inl rfl,nil,b'⟩

end

end HP3D.Profile.Runs.Depth
