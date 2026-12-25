module

public import HP3D.WindowEven

/-! The short transfers and the shifted bypasses. The far row at depth four reaches the first position of the frame. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

open Scene Lower.Patch
namespace Mask
open Expr

namespace Relay
def earlier : ℕ → Expr → Expr
  | 0,x => x
  | n+1,x => back (earlier n x)

def block : ℕ → Expr → Expr
  | 0,_ => lit true
  | 1,x => x
  | n+2,x => both x (back (block (n+1) x))

theorem earlier_read (x : Expr) (n : ℕ) :
    (earlier n x).input = Transfer.earlierAt n x.input := by
  induction n with
  | zero => rfl
  | succ n h => rw [earlier,input,h,Transfer.earlierAt]

theorem block_read (x : Expr) (n : ℕ) :
    (block n x).input = Transfer.allOf n x.input := by
  induction n with
  | zero => rfl
  | succ n h =>
    cases n with
    | zero =>
      funext a i
      change x.input a i = (x.input a i && true)
      simp
    | succ n => rw [block,input,input,h]; rfl

def prefixRun (n : ℕ) := both (block n d) (earlier (n-1) f)
def up (n : ℕ) := inv (earlier (n-1) d)
def four := both (both trail (back trail)) (back (back (back f)))
def source (n : ℕ) := both d (both (step one) (both (inv (back f)) (both (inv four) (up n))))
def middle (n : ℕ) := both (prefixRun n) (both (step one) (inv (step (step d))))
def far (n : ℕ) := both (block (n+1) vacant) (step vacant)

theorem prefix_read (n : ℕ) : (prefixRun n).input = Transfer.prefixD n := by
  rw [prefixRun,input,block_read,earlier_read]; rfl
theorem up_read (n : ℕ) : (up n).input = Transfer.upstream n := by
  rw [up,input,earlier_read]; rfl
theorem source_read (n : ℕ) : (source n).input = Transfer.source n := by
  simp only [source,input,up_read]
  rfl
theorem middle_read (n : ℕ) : (middle n).input = Transfer.middleAt n := by
  rw [middle,input,prefix_read]; rfl
theorem far_read (n : ℕ) : (far n).input = Transfer.farAt n := by
  rw [far,input,block_read]; rfl

def base (n : ℕ) := 63+3*(n-2)
def view (k : ℕ) : View :=
  let n := 2+(k-63)/3
  match k%3 with
  | 0 => ⟨source n,5⟩
  | 1 => ⟨middle n,4⟩
  | _ => ⟨far n,4⟩

def ask (c : Bypass.Code) := both (prefixRun c.1) (if c.2 then step d else step one)
def slots (n : ℕ) := both one (back (block n vacant))
def offer (c : Bypass.Code) := if c.2 then both (slots c.1) (step vacant) else slots c.1
def clear := both (inv d) (step (inv d))
def upper (n : ℕ) := both (up n) clear

theorem ask_read (c : Bypass.Code) : (ask c).input = Bypass.request c := by
  rw [ask,input,prefix_read,Bypass.request]; split <;> rfl
theorem slots_read (n : ℕ) : (slots n).input = Bypass.slots n := by
  simp only [slots,input,block_read]; rfl
theorem offer_read (c : Bypass.Code) : (offer c).input = Bypass.availableAt c := by
  simp only [offer,Bypass.availableAt]
  split
  · rw [input,slots_read]; rfl
  exact slots_read c.1
theorem upper_read (n : ℕ) : (upper n).input = Bypass.upperMask n := by
  rw [upper,input,up_read]; rfl

def shifted (n : ℕ) := 288+6*(n-2)
def req (c : Bypass.Code) := shifted c.1+c.2.toNat
def shiftView (k : ℕ) : View :=
  let n := 2+(k-288)/6
  let c := (n,decide (k%2=1))
  if k = 286 then ⟨inv d,3⟩ else if k = 287 then ⟨clear,3⟩ else
  ⟨match k%6 with
    | 0 | 1 => ask c
    | 2 | 3 => offer c
    | 4 => up n
    | _ => upper n,5⟩

end Relay

end Mask
end Local
end
end HP3D.Profile
