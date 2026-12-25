module

public import Mathlib.Data.Int.Basic

/-! A row is a list of center and partner tokens with their identities
preserved. Rotate after the first minimum partial sum. -/
@[expose] public section
namespace SquareFold.Alignment

variable {α β : Type}

def xs (L : List (α ⊕ β)) := L.filterMap Sum.getLeft?
def ys (L : List (α ⊕ β)) := L.filterMap Sum.getRight?

def net (L : List (α ⊕ β)) : ℤ := (xs L).length - ((ys L).length : ℤ)

theorem net_nil : net ([] : List (α ⊕ β)) = 0 := rfl

theorem net_append (A B : List (α ⊕ β)) : net (A++B) = net A+net B := by
  simp only [net,xs,ys,List.filterMap_append,List.length_append]
  omega

theorem net_x (x : α) (L : List (α ⊕ β)) : net (.inl x::L) = net L+1 := by
  rw [net,show xs (.inl x::L)=x::xs L from rfl,show ys (.inl x::L)=ys L from rfl,
    List.length_cons,net]
  omega

theorem net_y (y : β) (L : List (α ⊕ β)) : net (.inr y::L) = net L-1 := by
  rw [net,show xs (.inr y::L)=xs L from rfl,show ys (.inr y::L)=y::ys L from rfl,
    List.length_cons,net]
  omega

theorem net_cons (t : α ⊕ β) (L : List (α ⊕ β)) : net (t::L) = net [t]+net L :=
  net_append [t] L

def bottom : List (α ⊕ β) → List (α ⊕ β) × List (α ⊕ β)
  | [] => ([],[])
  | t::L =>
    let p := bottom L
    if net (t::p.1) < 0 then (t::p.1,p.2) else ([],t::L)

def turn (L : List (α ⊕ β)) := (bottom L).2 ++ (bottom L).1

def Good (L : List (α ⊕ β)) := ∀ A B, L=A++B → 0 ≤ net A

theorem minimum (L : List (α ⊕ β)) :
    L=(bottom L).1 ++ (bottom L).2 ∧
    ∀ A B, L=A++B → net (bottom L).1 ≤ net A := by
  induction L with
  | nil =>
    exact ⟨rfl,fun A B h => by
      have := List.append_eq_nil_iff.mp h.symm
      rw [this.1]; exact Int.le_refl _⟩
  | cons t L ih =>
    obtain ⟨e,z⟩ := ih
    constructor
    · rw [bottom]
      split
      · exact congrArg (t :: ·) e
      rfl
    intro A B h
    cases A with
    | nil =>
      rw [bottom]
      split <;> simp only [net_nil] <;> omega
    | cons v A =>
      obtain ⟨rfl,r⟩ := List.cons.inj h
      have := z A B r
      rw [bottom]
      have := net_cons t (bottom L).1
      have := net_cons t A
      split <;> simp only [net_nil] <;> omega

theorem turn_net (L : List (α ⊕ β)) : net (turn L) = net L := by
  have e := congrArg net (minimum L).1
  rw [net_append] at e
  rw [turn,net_append,e,Int.add_comm]

theorem turn_good {L : List (α ⊕ β)} (pos : 0 ≤ net L) : Good (turn L) := by
  obtain ⟨e,low⟩ := minimum L
  have s := congrArg net e
  rw [net_append] at s
  intro A B h
  rcases List.append_eq_append_iff.mp h with ⟨C,rfl,r⟩|⟨C,g,_⟩
  · have := low C (B++(bottom L).2) (e.trans (by rw [r,List.append_assoc]))
    rw [net_append]
    omega
  have := low ((bottom L).1++A) C (e.trans (by rw [g,List.append_assoc]))
  rw [net_append] at this
  omega

end SquareFold.Alignment
