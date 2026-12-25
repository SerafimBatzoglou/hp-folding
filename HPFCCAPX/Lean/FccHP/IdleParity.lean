module

public import FccHP.DivideGroup

/-! Every possible arm of an idle center has odd index, even
if it is read against the orientation of the printed word. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits : ℕ} {pos : 0 < bits} {w : Word} {l m r s t o e a b c d i j : ℕ}
  {A B C : ℕ → Idx w} {x y : Idx w} {xs ys : List (Tag (period bits))}

namespace Family
variable {p n : ℕ} {a' : Tag (period bits)}

theorem idle_odd (mem : a' ∈ idleList pos p) : a'.idx.val % 2 = 1 := by
  simp only [idleList,stream,List.mem_flatten,List.mem_ofFn] at mem
  obtain ⟨_,⟨_,rfl⟩,h⟩ := mem
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
  have two : 2 ∣ period bits := ⟨108*bits,by unfold period; omega⟩
  simp only [clock,tick,Nat.mod_mod_of_dvd _ two]
  omega

theorem idle_excludes (h : Enclosed w o ((seven bits pos).strand (idleList pos p)))
    (l : o ≤ x.val) (r : x.val < o+((seven bits pos).strand (idleList pos p)).length)
    (mid : Center x) (s : ℕ) : ¬ HasArm (seven bits pos) x (calendar bits pos s) := by
  obtain ⟨u,t,v,eq,left,right⟩ := h.find_visit l r
  have odd := idle_odd (pos := pos) (p := p) (a' := t) (by rw [eq]; simp)
  rw [eq] at h
  have visit := h.at_split
  rw [(visit.inspect left right).2.mp mid]
  rintro ⟨_,leg⟩
  have two : 2 ∣ period bits := ⟨108*bits,by unfold period; omega⟩
  have even : (calendar bits pos s).idx.val % 2 = 0 := by
    simp only [calendar,Nat.mod_mod_of_dvd _ two]
    omega
  rcases visit.classify leg with ⟨e,_⟩|⟨e,_⟩
  · rw [e] at even
    exact absurd (odd.symm.trans even) (by decide)
  · rw [e] at even
    omega

theorem idle_suffix (h : Enclosed w o ((seven bits pos).assemble d
    (List.replicate n (idleList pos p))))
    (l : o ≤ x.val) (r : x.val < o+((seven bits pos).assemble d
      (List.replicate n (idleList pos p))).length)
    (mid : Center x) (s : ℕ) : ¬ HasArm (seven bits pos) x (calendar bits pos s) := by
  let f := fun _ : Fin n => idleList pos p
  have e : List.ofFn f ++ [] = List.replicate n (idleList pos p) := by
    simp [f,List.ofFn_const]
  rw [← e] at h r
  obtain ⟨a,_,eq,part,_⟩ := divide_group f [] h
  simp only [assemble_nil,List.length_nil,Nat.add_zero] at eq
  obtain ⟨i,lo,hi⟩ := part.cover x l (by rw [eq]; exact r) mid
  exact idle_excludes (part.enclosed i) lo hi mid s

end Family
end FccHP.Seven
