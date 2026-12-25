module

public import CubicHP.Roles

/-! Work in letter coordinates. Unit-speed movement along the chain
    transfers a ready box to every relevant gate of a supply interval. -/
@[expose] public section
namespace CubicHP

namespace Fold
variable {w : Word} {i j : Idx w} {f : Fold w}

theorem distance_forward (f : Fold w) {d : ℕ} (eq : j.val = i.val+d) :
    f.pos j ∈ box d (f.pos i) := by
  induction d generalizing j with
  | zero =>
    rw [Nat.add_zero] at eq
    rw [Fin.ext eq]
    exact box_refl ..
  | succ d ih =>
    let k : Idx w := ⟨i.val+d,by omega⟩
    exact box_add (ih (j := k) rfl) (adj_box (f.step k j eq.symm))

theorem distance (f : Fold w) {d : ℕ} (a : i.val ≤ j.val+d) (b : j.val ≤ i.val+d) :
    f.pos j ∈ box d (f.pos i) := by
  rcases le_total i.val j.val with le|le
  · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le le
    exact box_mono (f.distance_forward e) (by omega)
  · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le le
    exact box_symm (box_mono (f.distance_forward e) (by omega))

theorem Ready.index {d r : ℕ} (c : f.Ready d (f.pos i))
    (a : i.val+r ≤ j.val+d) (b : j.val+r ≤ i.val+d) :
    f.Ready r (f.pos j) :=
  c.near (f.distance (d := d-r) (by omega) (by omega))

end Fold

theorem ordinary_tip {w : Word} {i j : Idx w}
    (s : Syntax w) (m : Middle j) (bond : Along i j) (reg : Regular i) :
    ∃ k, Hot w k ∧
      ((i.val + 1 = j.val ∧ i.val = k + 4) ∨ (j.val + 1 = i.val ∧ k = i.val + 4)) := by
  obtain ⟨_,p,step,hp⟩ := s.next_terminal m (along_symm bond)
  have ne : j.val ≠ p.val := by
    intro e
    have h := mem_hs.mp m.1
    rw [Fin.ext e,hp] at h
    contradiction
  obtain ⟨_,_,k,b⟩ := reg _ step hp
  have := b.indices
  unfold Along at bond
  exact ⟨k.val,(hot_val k).mpr b.stop,by omega⟩

namespace Spell
variable {g m B b : ℕ} {ss pre post : List Strand} {s : Strand} {l r u v : List ℕ}
  {f : Fold (word g m ss)}

theorem end_left (e : ss = pre ++ s::post) :
    ∃ i : Idx (word g m ss), i.val = offset g m pre s + 1 ∧ i ∈ hs _ ∧ ¬ Regular i := by
  have a : Address g m ss (offset g m pre s+2) pre s post [] s.gates :=
    ⟨e,rfl,by simp [span]⟩
  obtain ⟨j,eq,mj⟩ := a.middle
  have sy := syntax_word g m ss
  obtain ⟨i,_,ij,_⟩ := sy.capped.neighbors mj.1
  refine ⟨i,by omega,mj.2 i (.inr ij),?_⟩
  intro reg
  obtain ⟨k,hk,t⟩ := ordinary_tip sy mj (.inl ij) reg
  have cold := cold_before g m pre s post k (by omega)
  rw [← e] at cold
  exact cold hk

theorem end_right (e : ss = pre ++ s::post) :
    ∃ i : Idx (word g m ss), i.val = offset g m pre s + span s.gates + 3 ∧
      i ∈ hs _ ∧ ¬ Regular i := by
  have a : Address g m ss (offset g m pre s+span s.gates+2) pre s post s.gates [] :=
    ⟨e,by simp,rfl⟩
  obtain ⟨j,eq,mj⟩ := a.middle
  have sy := syntax_word g m ss
  obtain ⟨_,i,_,ji⟩ := sy.capped.neighbors mj.1
  refine ⟨i,by omega,mj.2 i (.inl ji),?_⟩
  intro reg
  obtain ⟨k,hk,t⟩ := ordinary_tip sy mj (.inr ji) reg
  have cold := cold_after g m pre s post
  rw [← e,show offset g m pre s + span s.gates + 7 = k by omega] at cold
  exact cold hk

theorem Event.interior (e : Event g m ss) (one : e.q = 1)
    (a : Around B e.l e.r u l v) {i : Idx (word g m ss)}
    (hit : i = e.left ∨ i = e.right) (c : f.Ready (50*B) (f.pos i)) :
    (∃ p, u = p ++ [2]) ∧ (∃ t, v = 2::t) := by
  have bound := a.plain.bound
  have len := a.short
  have off := a.position
  have eq : e.left.val = offset g m e.pre e.s + span e.l + 3 := rfl
  have step := e.right_eq
  have where_i : i.val = e.left.val ∨ i.val = e.right.val :=
    hit.imp (congrArg Fin.val) (congrArg Fin.val)
  have full := e.gates
  rw [one,a.full] at full
  constructor
  · apply a.start.resolve_left
    intro z
    rw [z,show span [] = 0 by rfl] at off
    obtain ⟨j,ej,hj,no⟩ := end_left (g := g) (m := m) e.strand
    exact no (c.joins j hj (f.distance (by omega) (by omega)))
  · apply a.stop.resolve_left
    intro z
    rw [z,List.append_nil] at full
    obtain ⟨j,ej,hj,no⟩ := end_right (g := g) (m := m) e.strand
    rw [full,span_append,pass_span] at ej
    exact no (c.joins j hj (f.distance (by omega) (by omega)))

end Spell
end CubicHP
