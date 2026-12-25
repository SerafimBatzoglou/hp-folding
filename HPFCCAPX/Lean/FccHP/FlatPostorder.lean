module

public import FccHP.FlatNode

/-! A leaf occupies no space. A literal uses the old output twice. A binary operation follows both subtrees. -/
@[expose] public section
namespace FccHP.Flat
open Source Verifier Protect Layout NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

def tip (t n : ℕ) (v : X → ℕ) (f : Form X) :=
  match f with
  | .leaf x => v x
  | _ => t+n+f.cost-1

def block (t : ℕ) (v : X → ℕ) (n : ℕ) : Form X → List Node
  | .leaf _ => []
  | .lit b => [⟨prev t n,prev t n,fun _ _ => b⟩]
  | .bin op l r =>
    block t v n l ++ block t v (n+l.cost) r ++ [⟨tip t n v l,tip t (n+l.cost) v r,op⟩]

theorem block_length (t : ℕ) (v : X → ℕ) (n : ℕ) (f : Form X) :
    (block t v n f).length = f.cost := by
  induction f generalizing n <;> simp [block,Form.cost,add_assoc, *]

theorem exact_tip (b : Bank t) (v : X → b.Pin) (f : Form X) :
    rank (f.emit b v).pin = tip t b.n (rank ∘ v) f := by
  by_cases h : 0 < f.cost
  · have e := last_gate b v f h
    have size := Form.emit_size b v f
    have g : tip t b.n (rank ∘ v) f = t+b.n+f.cost-1 := by
      cases f with
      | leaf => exact False.elim (Nat.lt_irrefl 0 h)
      | lit => rfl
      | bin => rfl
    omega
  cases f with
  | leaf => rfl
  | lit => exact False.elim (h (by simp [Form.cost]))
  | bin => simp [Form.cost] at h

theorem postorder (b : Bank t) (v : X → b.Pin) (f : Form X) (h : Ready b) :
    view (f.emit b v).next = view b ++ block t (rank ∘ v) b.n f := by
  induction f generalizing b with
  | leaf => simp [Form.emit,Bank.same,block]
  | lit c =>
    change view (b.gate b.circuit.out b.circuit.out (fun _ _ => c)).next = _
    rw [add,h]
    rfl
  | bin op l r ih il =>
    let a := l.emit b v
    let c := r.emit a.next (a.keep ∘ v)
    have e : rank ∘ (a.keep ∘ v) = rank ∘ v := funext (fun x => emit_keeps b v l (v x))
    change view (c.next.gate (c.keep a.pin) c.pin op).next = _
    rw [add,show rank (c.keep a.pin) = _ from emit_keeps a.next (a.keep ∘ v) r a.pin]
    rw [show rank a.pin = _ from exact_tip b v l,
      show rank c.pin = _ from exact_tip a.next (a.keep ∘ v) r,
      show view c.next = _ from il _ _ (ready_emit b v l h),e]
    rw [show view a.next = _ from ih b v h,show a.next.n = _ from Form.emit_size b v l]
    simp only [block,List.append_assoc]

end FccHP.Flat
