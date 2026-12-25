module

public import HP3D.StripBinary

/-! A chain of individual requests can start or end on either side. Discard at most one request at each end to obtain the paired strip. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library

theorem Call.sides (c : Call) : facing c.panel.x c.panel.y := by
  have h := (bounds c.i).1
  simp only [Panel.ready,Panel.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1.1.1.1.1.1

theorem Call.Next.alternate {c d : Call} (h : c.Next d) :
    (c.panel.x=0 ↔ d.panel.y=0) ∧ (c.panel.y=0 ↔ d.panel.x=0) := by
  have a := c.sides
  have b := d.sides
  have t := h.1.1
  unfold facing at a b
  unfold Bend.allowed at t
  omega

namespace Train

def word (l : List Call) := l.flatMap Call.word
def total (l : List Call) := (l.map Call.amount).sum

def Good (M : ℕ) (l : List Call) :=
  (∀ c ∈ l, c.amount ≤ M) ∧ l.IsChain Call.Next

def Starts (l : List Call) := ∀ c ∈ l.head?, c.panel.x=0

variable {M : ℕ} {l : List Call}

theorem Good.tail {c : Call} (h : Good M (c::l)) : Good M l :=
  ⟨fun d a => h.1 d (List.mem_cons_of_mem _ a),h.2.tail⟩

theorem Good.pack (h : Good M l) (s : Starts l) :
    ∃ m : List Duo, Valid (12018+4*M) m ∧ 2*total l ≤ income m + 2*M ∧
      (∃ b, word l = read m ++ b) ∧
      ∀ p : Duo, (p.b::l).IsChain Call.Next → (p::m).IsChain Duo.Next := by
  induction l using List.twoStepInduction with
  | nil =>
    exact ⟨[],⟨by omega,by simp,by simp⟩,by simp [total],⟨[],rfl⟩,by simp⟩
  | singleton x =>
    have a := h.1 x List.mem_cons_self
    refine ⟨[],⟨by omega,by simp,by simp⟩,?_,⟨x.word,by simp [word,read]⟩,by simp⟩
    simp [total,income]; omega
  | cons_cons x y l ih _ =>
    have f : x.panel.x=0 := s x (by simp)
    obtain ⟨a,b⟩ := List.isChain_cons_cons.mp h.2
    have g := a.alternate.1.mp f
    let u : Duo := ⟨x,y,a,f,g⟩
    have t : Starts l := by
      intro c e
      cases l with
      | nil => simp at e
      | cons d l =>
        simp at e
        subst c
        exact (List.isChain_cons_cons.mp b).1.alternate.2.mp g
    obtain ⟨m,w,z,⟨r,q⟩,v⟩ := ih h.tail.tail t
    refine ⟨u::m,⟨by omega,?_,v u b⟩,?_,⟨r,?_⟩,?_⟩
    · rw [List.forall_mem_cons]
      have e := h.1 x List.mem_cons_self
      have k := h.tail.1 y List.mem_cons_self
      refine ⟨?_,w.2.1⟩
      change 2*(x.amount+y.amount) ≤ _
      omega
    · change 2*(x.amount+(y.amount+total l)) ≤ 2*(x.amount+y.amount)+income m+2*M
      omega
    · change x.word ++ (y.word ++ word l)=(x.word++y.word)++read m++r
      rw [q]; simp only [List.append_assoc]
    intro p e
    exact List.isChain_cons_cons.mpr ⟨(List.isChain_cons_cons.mp e).1,v u b⟩

theorem Good.offer (h : Good M l) :
    ∃ v, Offered (12018+4*M) (word l) v ∧ 2*total l ≤ v+4*M := by
  by_cases a : Starts l
  · obtain ⟨m,w,z,⟨r,q⟩,_⟩ := h.pack a
    exact ⟨income m,⟨m,w,le_rfl,[],r,q⟩,by omega⟩
  cases l with
  | nil => simp [Starts] at a
  | cons x l =>
    have t : x.panel.x ≠ 0 := by simpa [Starts] using a
    have u := x.sides
    unfold facing at u
    have s : Starts l := by
      intro y e
      cases l with
      | nil => simp at e
      | cons b l =>
        simp at e
        subst y
        exact (List.isChain_cons_cons.mp h.2).1.alternate.2.mp (by omega)
    obtain ⟨m,w,z,⟨r,q⟩,_⟩ := h.tail.pack s
    refine ⟨income m,⟨m,w,le_rfl,x.word,r,?_⟩,?_⟩
    · change x.word ++ word l = _
      rw [q,List.append_assoc]
    have e := h.1 x List.mem_cons_self
    change 2*(x.amount+total l) ≤ _
    omega

end Train
end Detour.Library

end HP3D.Profile.Runs.Strip
