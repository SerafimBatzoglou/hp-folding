module

public import HP3D.StripShorten

/-! Original chains with bounded interiors and plain bridge charges. Build a mask from all their bridges, and realize any marked expansion as a chain with the same outer indices. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library.Dense

structure Ordinary (M Z : ℕ) (c : Call) (j : ℕ) : Prop where
  left : entry c.i ∈ allRows
  right : entry j ∈ allRows
  bound : c.amount ≤ M
  short : c.inside.length ≤ 27
  limit : c.exit.length ≤ Z+1
  legal : c.panel.legal (entry j).panel c.exit
  cost : c.v ≤ c.panel.across (entry j).panel+plainCost c.exit

inductive Stock (M Z : ℕ) : ℕ → ℕ → Flags → ℕ → Prop
  | one {c : Call} {j : ℕ} (h : Ordinary M Z c j) :
      Stock M Z c.i j c.word c.amount
  | cons {c : Call} {j k v : ℕ} {t : Flags} (h : Ordinary M Z c j)
      (r : Stock M Z j k t v) : Stock M Z c.i k (c.word++t) (c.amount+v)

def slotsOf (c : Call) := zeros c.inside.length ++ List.replicate c.exit.length true

variable {c : Call} {i j k n v M Z : ℕ} {a b f t w : Flags}

theorem slotsLength (c : Call) : (slotsOf c).length=c.word.length := by
  simp [slotsOf,Call.word]

theorem spaced_nil : Spaced [] := by intro i; simp [Train.lead]

theorem Ordinary.spaced (h : Ordinary M Z c j) (e : Spaced b) :
    Spaced (slotsOf c++b) := by
  have p := c.leaves
  have k : ∀ d : ℕ, Spaced (List.replicate d true ++ b) := by
    intro d
    induction d with
    | zero => exact e
    | succ d ih => rw [List.replicate_succ,List.cons_append]; exact ih.mark
  rw [slotsOf,List.append_assoc]
  apply (k c.exit.length).extend _ h.short
  obtain ⟨d,g⟩ := Nat.exists_eq_succ_of_ne_zero
    (show c.exit.length≠0 by simpa using p)
  rw [g,List.replicate_succ,List.cons_append,Train.lead]

theorem Ordinary.build (h : Ordinary M Z c j) (e : Marked (slotsOf c) c.word w n) :
    Segment (M+Z+1187) c.i j w (c.amount+n) := by
  rw [slotsOf,Call.word] at e
  obtain ⟨x,y,r,s,rfl,rfl,p,q⟩ := e.cut (length_zeros _)
  obtain ⟨rfl,rfl⟩ := p.interior (by simp [zeros])
  rw [zero_add]
  have a := Gate.old h.left h.right h.legal h.cost
  have k := h.bound
  unfold Call.amount at k
  exact (q.inflate []).insert h.right a rfl (by omega) h.limit

theorem Stock.slots (h : Stock M Z i j f v) :
    ∃ b, Spaced b ∧ b.length=f.length ∧
      ∀ w n, Marked b f w n → Segment (M+Z+1187) i j w (v+n) := by
  induction h with
  | @one c j p =>
    exact ⟨slotsOf c,by simpa using p.spaced spaced_nil,slotsLength c,fun _ _ => p.build⟩
  | @cons c j k v t p r ih =>
    obtain ⟨b,e,x,u⟩ := ih
    refine ⟨slotsOf c++b,p.spaced e,by simp [slotsLength,x],?_⟩
    intro w n a
    obtain ⟨l,y,r,s,rfl,rfl,z,h⟩ := a.cut (slotsLength c)
    rw [show c.amount+v+(r+s)=c.amount+r+(v+s) by omega]
    exact (p.build z).join (u _ _ h)

theorem Stock.restore (h : Stock M Z i j f v) (e : Flexible f w n) :
    Segment (M+Z+1187) i j w (v+n) := by
  obtain ⟨b,t,s,g⟩ := h.slots
  exact g _ _ (e b t s)

end Detour.Library.Dense

end HP3D.Profile.Runs.Strip
