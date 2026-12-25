module

public import HP3D.Transverse

/-! Reversing a placed row keeps its H sites, its physical
footprint and the budget for straight runs. -/
@[expose] public section
namespace HP3D
open FccHP Letter Grid

def retrace (p : Path) := p.reverse.map (fun d => -d)

theorem Short.retrace {n : ℕ} {p : Path} (h : Short n p) : Short n (retrace p) := by
  obtain ⟨s,e,rfl⟩ := h
  refine ⟨s.reverse.map (fun r => (r.1,-r.2)), by simpa using e,?_⟩
  clear e
  induction s with
  | nil => rfl
  | cons r s ih =>
    simp [expand,HP3D.retrace,List.flatMap_append] at ih ⊢
    exact ih

theorem Grid.steps_back (v : Track) (n : ℕ) :
    steps (fun i => v (n-i)) n = retrace (steps v n) := by
  apply List.ext_getElem
  · simp [retrace]
  intro i h k
  unfold retrace at k ⊢
  simp only [steps_get,List.getElem_map,List.getElem_reverse]
  simp only [steps_length] at h ⊢
  rw [neg_sub,show n-1-i+1 = n-i by omega,show n-1-i = n-(i+1) by omega]

namespace Lower

theorem core_append (a : Gaps) (n : ℕ) :
    core (a ++ [n]) = core a ++ List.replicate n P ++ [H] := by
  simp [core_split,body]

theorem core_rev (a : Gaps) : core a.reverse = (core a).reverse := by
  induction a with
  | nil => rfl
  | cons n a ih => simp [core,core_append,ih]

theorem span_rev (a : Gaps) : span a.reverse = span a := by
  have := congrArg List.length (core_rev a)
  simpa [core_length] using this

theorem Placed.reverse {a : Gaps} {s : Set Cell} {x y : Cell} {n : ℕ} {B : Finset Site}
    (h : Placed a s x y n B) : Placed a.reverse s y x n B := by
  obtain ⟨v,t,p,g,u⟩ := h
  unfold Placed
  rw [span_rev,core_rev]
  refine ⟨_,t.reverse,?_,?_,?_⟩
  · intro i hi j hj e
    have := p _ (Nat.sub_le ..) _ (Nat.sub_le ..) e
    omega
  · rw [steps_back]
    exact g.retrace
  intro z l
  obtain ⟨i,hi,b,d⟩ := u z l
  refine ⟨span a-i,by omega,?_,?_⟩
  · rw [List.getElem?_reverse (by rw [core_length]; omega),core_length,
      show span a+1-1-(span a-i) = i by omega]
    exact b
  rw [show span a-(span a-i) = i by omega]
  exact d

namespace Row

def back (w : Row) (n : ℕ) : Row := ⟨w.along n,w.y,w.z,!w.rev,w.face⟩

theorem back_along (w : Row) (n : ℕ) (i : ℤ) :
    (w.back n).along i = w.along (n-i) := by
  cases e : w.rev <;> simp [back,along,e] <;> omega

theorem back_port (w : Row) (n : ℕ) (i : ℤ) :
    (w.back n).port i = w.port (n-1-i) := by
  cases e : w.rev <;> simp [back,port,line,along,e] <;> omega

theorem back_point (w : Row) {n i : ℕ} (h : i ≤ n) :
    (w.back n).pointAt i = w.pointAt (n-i) := by
  rw [pointAt,pointAt,w.back_along,Nat.cast_sub h]
  rfl

theorem from_back {w : Row} {a : Gaps} {s : Set Cell} {n k : ℕ} {B : Finset Site}
    (h : Placed a.reverse s ((w.back n).pointAt 0) ((w.back n).pointAt n) k B) :
    Placed a s (w.pointAt 0) (w.pointAt n) k B := by
  have f := h.reverse
  rwa [List.reverse_reverse,back_point _ le_rfl,back_point _ (Nat.zero_le _),
    Nat.sub_self,Nat.sub_zero] at f

end Row
end Lower

theorem Profile.segment_reverse {a : Gaps} {s n : ℕ} (h : s+n ≤ a.length) :
    segment a.reverse (a.length-(s+n)) n = (segment a s n).reverse := by
  simp only [segment,List.reverse_take,List.length_drop,List.reverse_drop,List.drop_take]
  rw [show a.length-s-n = a.length-(s+n) by omega]
  simp; omega

end HP3D
