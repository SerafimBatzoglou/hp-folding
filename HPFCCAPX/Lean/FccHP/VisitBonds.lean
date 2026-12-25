module

public import FccHP.VisitPlace

/-! Read every PH and HP pair from the literal visit and check
the mark between its two assigned sites. -/
@[expose] public section
namespace FccHP.Stack
open Route Letter
variable {m n q k M : ℕ} {L : Alphabet q k M} {b : Tag q} {V : Visit} {s t x : ℤ}

namespace Visit.Fits
variable (e : V.Fits L b)
include e

theorem before_mark (lo : V.l ≤ x) (lt : x < V.a) :
    cart (x,V.y,V.z) ∈ (V.place (L.visit b)).black ∧
    outer V.a V.y V.z x ∈ (V.place (L.visit b)).marks (cart (x,V.y,V.z)) := by
  have left := e.left
  have len := L.visit_length b
  let h := (x-V.l).toNat
  have he : (h : ℤ) = x-V.l := by unfold h; omega
  have bound : h < L.half b.flip := by omega
  let i : Idx (L.visit b) := ⟨2*h,by omega⟩
  let j : Idx (L.visit b) := ⟨2*h+1,by omega⟩
  have text := (Prints.all (L.visit b)).before
  have ri : (L.visit b).get i = P := by
    rw [text.zig_at (r := 2*h) (by omega) (by simp [i]),zig,ite_eq_left (by omega)]
  have rj : (L.visit b).get j = H := by
    rw [text.zig_at (r := 2*h+1) (by omega) (by simp [j]),zig,
      ite_eq_right (by omega)]
    rfl
  let f := V.place (L.visit b)
  have si : f.pos i = outer V.a V.y V.z x := by
    change cart (V.point i.val) = _
    rw [point,ite_eq_left (by dsimp [i,mid]; omega)]
    rw [outer,ite_eq_left lt]
    apply congrArg cart
    simp [i]
    omega
  have sj : f.pos j = cart (x,V.y,V.z) := by
    change cart (V.point j.val) = _
    rw [point,ite_eq_left (by dsimp [j,mid]; omega)]
    apply congrArg cart
    simp [j]
    omega
  have alt : j ∈ FccHP.alt i := mem_alt.mpr ⟨.inl rfl,by rw [ri,rj]; decide⟩
  exact ⟨Finset.mem_image.mpr ⟨j,mem_hs.mpr rj,sj⟩,
    f.mem_marks.mpr ⟨j,sj,i,alt_symm alt,si⟩⟩

theorem after_mark (lo : x ≤ V.r) (lt : V.a < x) :
    cart (x,V.y,V.z) ∈ (V.place (L.visit b)).black ∧
    outer V.a V.y V.z x ∈ (V.place (L.visit b)).marks (cart (x,V.y,V.z)) := by
  have left := e.left
  have right := e.right
  have len := L.visit_length b
  let h := (x-V.a-1).toNat
  have he : (h : ℤ) = x-V.a-1 := by unfold h; omega
  have bound : h < L.half b := by omega
  let i : Idx (L.visit b) := ⟨2*L.half b.flip+1+2*h,by omega⟩
  let j : Idx (L.visit b) := ⟨2*L.half b.flip+1+2*h+1,by omega⟩
  have text := (Prints.all (L.visit b)).after.after
  rw [pairs_length] at text
  have ri : (L.visit b).get i = H := by
    rw [text.zig_at (r := 2*h) (by omega) (by simp [i]),zig,ite_eq_left (by omega)]
  have rj : (L.visit b).get j = P := by
    rw [text.zig_at (r := 2*h+1) (by omega) (by simp [j,Nat.add_assoc]),zig,
      ite_eq_right (by omega)]
    rfl
  let f := V.place (L.visit b)
  have si : f.pos i = cart (x,V.y,V.z) := by
    change cart (V.point i.val) = _
    rw [point,ite_eq_right (by dsimp [i,mid]; omega),ite_eq_right (by dsimp [i,mid]; omega)]
    apply congrArg cart
    simp [i,mid]
    omega
  have sj : f.pos j = outer V.a V.y V.z x := by
    change cart (V.point j.val) = _
    rw [point,ite_eq_right (by dsimp [j,mid]; omega),ite_eq_right (by dsimp [j,mid]; omega)]
    rw [outer,ite_eq_right (by omega)]
    apply congrArg cart
    simp [j,mid]
    omega
  have alt : j ∈ FccHP.alt i := mem_alt.mpr ⟨.inl rfl,by rw [ri,rj]; decide⟩
  exact ⟨Finset.mem_image.mpr ⟨i,mem_hs.mpr ri,si⟩,
    f.mem_marks.mpr ⟨i,si,j,alt,sj⟩⟩

end Visit.Fits
end FccHP.Stack
