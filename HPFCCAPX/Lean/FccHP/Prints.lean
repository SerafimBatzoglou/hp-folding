module

public import FccHP.ComparePackets

/-! Literal substring at an absolute offset in a binary word.
All indices used by geometric statements are indices of the full word. -/
@[expose] public section
namespace FccHP
open Letter
variable {w u v : Word} {i j : Idx w} {o n m k r s M q : ℕ}
  {L : Alphabet q k M} {a t : Tag q}

structure Prints (w : Word) (o : ℕ) (u : Word) : Prop where
  room : o + u.length ≤ w.length
  read : ∀ (i : Idx w) (r : Idx u), i.val = o + r.val → w.get i = u.get r

namespace Prints

theorem all (w : Word) : Prints w 0 w := by
  refine ⟨by omega,?_⟩
  intro i j e
  rw [Fin.ext (show i.val = j.val by omega)]

theorem before (h : Prints w o (u ++ v)) : Prints w o u := by
  have bound := h.room
  rw [List.length_append] at bound
  refine ⟨by omega,?_⟩
  intro i j e
  have hj : j.val < (u++v).length := by rw [List.length_append]; omega
  rw [h.read i ⟨_,hj⟩ e]
  simp only [List.get_eq_getElem,List.getElem_append_left j.isLt]

theorem after (h : Prints w o (u ++ v)) : Prints w (o+u.length) v := by
  have bound := h.room
  rw [List.length_append] at bound
  refine ⟨by omega,?_⟩
  intro i j e
  have hj : u.length+j.val < (u++v).length := by rw [List.length_append]; omega
  have eq : i.val = o+(u.length+j.val) := by omega
  rw [h.read i ⟨_,hj⟩ eq]
  simp [List.get_eq_getElem,List.getElem_append_right (Nat.le_add_right u.length j.val)]

theorem single {c : Letter} (h : Prints w o [c]) (e : i.val = o) : w.get i = c :=
  h.read i ⟨0,by simp⟩ e

theorem sub (h : Prints w o u) (g : Prints u n v) : Prints w (o+n) v := by
  have := h.room
  have := g.room
  refine ⟨by omega,?_⟩
  intro i j e
  let t : Idx u := ⟨n+j.val,by omega⟩
  exact (h.read i t (by dsimp [t]; omega)).trans (g.read t j rfl)

end Prints

def Preceded (w : Word) (o : ℕ) (c : Letter) :=
  ∀ i : Idx w, i.val+1 = o → w.get i = c

def Followed (w : Word) (o : ℕ) (c : Letter) :=
  ∀ i : Idx w, i.val = o → w.get i = c

end FccHP
