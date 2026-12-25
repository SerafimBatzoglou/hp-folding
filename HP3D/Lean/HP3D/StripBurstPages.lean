module

public import HP3D.StripFlexPages
public import HP3D.StripBurstBank

/-! The same sixteen-position lookup rule preserves every BURST block check. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane.Run.Pages


def fetch (bank : Bank) (b u : ℕ) : Option Node :=
  let j := (u >>> 10)%2048
  if j < b then (Flex.Packed.Pages.read (bank j) (u%1024)).map summary else none

def inputs (bank : Bank) (b : ℕ) : ℕ → ℕ → Option (List Node)
  | 0, _ => some []
  | n+1, u =>
    match fetch bank b u with
    | none => none
    | some i => (inputs bank b n (u >>> 21)).map (i::·)

def stepOne (q : ℕ → Sheet) (l : List Node) (u : ℕ) : Option Node :=
  match Flex.Packed.Pages.read l (left u), Flex.Packed.Pages.read l (right u) with
  | some i,some j => Node.build q (header u) (count u) (body u) i j
  | _,_ => none

def replay (q : ℕ → Sheet) : List Node → List ℕ → Option (List Node)
  | l,[] => some l
  | l,u::s =>
    match stepOne q l u with
    | none => none
    | some i => replay q (i::l) s

def output (m : List Node) (c : ℕ) : Bool :=
  match Flex.Packed.Pages.read m (c%65536) with
  | none => false
  | some i =>
    let j := summary c
    j.head.same i.head && check 20 8400 j.value && allows j.value i.value

def verify (q : ℕ → Sheet) (bank : Bank) (b n u : ℕ) (s : List ℕ) : Bool :=
  match inputs bank b n u with
  | none => false
  | some l =>
    match replay q l s with
    | none => false
    | some m => (bank b).all (output (m.take s.length))

variable {q : ℕ → Sheet} {bank : Bank} {b n u : ℕ} {s : List ℕ}

theorem inputs_eq (bank : Bank) (b n u : ℕ) : inputs bank b n u = load bank b n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have e : fetch bank b u = source bank b u := by simp only [fetch,source,Flex.Packed.Pages.read_eq]
    rw [inputs,load,e]
    cases source bank b u <;> simp [ih]

theorem replay_eq (q : ℕ → Sheet) (l : List Node) (s : List ℕ) :
    replay q l s = Run.run q l s := by
  induction s generalizing l with
  | nil => rfl
  | cons u s ih =>
    have e : stepOne q l u = Run.step q l u := by
      simp only [stepOne,Run.step,Flex.Packed.Pages.read_eq]
      rfl
    rw [replay,Run.run,e]
    cases Run.step q l u <;> simp [ih]

theorem verify_eq (q : ℕ → Sheet) (bank : Bank) (b n u : ℕ) (s : List ℕ) :
    verify q bank b n u s = block q bank b n u s := by
  have e : output = reports := by
    funext l c
    simp only [output,reports,Flex.Packed.Pages.read_eq]
    rfl
  simp only [verify,block,inputs_eq,replay_eq,e]
  rfl

theorem link {t : Bool → List Shape} (a : Book t) (e : Verified t q)
    (h : verify q bank b n u s) : Link t bank b :=
  Run.link (s:=s) (u:=u) (n:=n) a e ((verify_eq ..) ▸ h)

end Burst.Lane.Run.Pages

end Detour.Library
end HP3D.Profile.Runs.Strip
