module

public import FccHP.FlatStage

/-! A flat list of independent gate blocks for the initial layer, all transition layers, and final readout. -/
@[expose] public section
namespace FccHP.Flat
open Source Verifier Protect Layout NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

variable (idx : Cell D ≃ Fin d) (u : Data) (k r : ℕ)

def tickNodes (j : ℕ) :=
  uniform (k+1) (cost d) (numbers idx u k r j) (base d k r j) (transForms idx r)

def through (T : ℕ) :=
  initNodes idx u k r ++ (List.range T).flatMap (tickNodes idx u k r)

theorem stage_view (h : limit u k ≤ r) (j : ℕ) :
    view (stage idx u k r j).bank = through idx u k r j := by
  induction j with
  | zero =>
    rw [through,List.range_zero,List.flatMap_nil,List.append_nil]
    exact init_view idx u k r
  | succ j ih =>
    rw [turn]
    let p := stage idx u k r j
    change view (Bus.grow p.bank p.pin _ (transForms idx r)).next = _
    rw [row _ _ _ _ (stage_ready idx u k r j),ih,stage_pins _ _ _ _ h,stage_size _ _ _ _ h,
      batch_eq _ (fixed idx r)]
    simp [through,List.range_succ,tickNodes]

def reads (m : ℕ) (j : Fin (m+1)) :=
  observeBit idx (loc r j.val) (fun s => s.getD false)

theorem read_cost (m : ℕ) (i : Fin (m+1)) : (reads idx r m i).cost = 1+d*(1+1) := by
  apply existsCost
  intro _
  rfl

def schedule (L T : ℕ) :=
  let r := Source.radius L T
  through idx u k r T ++
    uniform (k+1) (1+d*(1+1)) (numbers idx u k r T) (base d k r T) (reads idx r (L+T))

theorem exact_schedule (L T : ℕ) (h : limit u k ≤ L) :
    view (outputs idx u k L T).bank = schedule idx u k L T := by
  let s := Source.radius L T
  have b : limit u k ≤ s := h.trans (Nat.le_add_right _ _)
  let p := stage idx u k s T
  change view (Bus.grow p.bank p.pin _ (reads idx s (L+T))).next = _
  rw [row _ _ _ _ (stage_ready idx u k s T),stage_view _ _ _ _ b,
    stage_pins _ _ _ _ b,stage_size _ _ _ _ b,batch_eq _ (read_cost idx s (L+T))]
  rfl

end FccHP.Flat
