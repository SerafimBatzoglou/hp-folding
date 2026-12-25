module

public import HP3D.StripFlexLinks

/-! Look up records sixteen at a time. This preserves the entire verifier as a Boolean function. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

namespace Packed
open Burst.Lane HP3D.Wide

namespace Pages

variable {α : Type}

def page (i : ℕ) (s : List α) : ℕ → Option α
  | 0 => s[i]?
  | a+1 => page i (s.drop 16) a

def read (l : List α) (n : ℕ) := page (n%16) l (n/16)

theorem page_eq (i : ℕ) (l : List α) (a : ℕ) :
    page i l a = l[16*a+i]? := by
  induction a generalizing l with
  | zero => simp [page]
  | succ a ih =>
    rw [page,ih,List.getElem?_drop,show 16 + (16*a+i)=16*(a+1)+i by omega]

theorem read_eq (l : List α) (n : ℕ) : read l n = l[n]? := by
  rw [read,page_eq,show 16*(n/16)+n%16=n by omega]

def fetch (bank : Bank) (b u : ℕ) : Option Lane.Node :=
  let j := (u >>> 12)%1048576
  if j < b then (read (bank j) (u%4096)).map summary else none

def inputs (bank : Bank) (b : ℕ) : ℕ → ℕ → Option (List Lane.Node)
  | 0, _ => some []
  | n+1, u =>
    match fetch bank b u with
    | none => none
    | some i => (inputs bank b n (u >>> 32)).map (i::·)

def stepOne (q : Plan) (l : List Lane.Node) (u : ℕ) : Option Lane.Node :=
  match read l (u%65536), read l ((u >>> 16)%65536) with
  | some i,some j => build q (frame (u >>> 32)) ((u >>> 68)%2048) (u >>> 79) i j
  | _,_ => none

def replay (q : Plan) : List Lane.Node → List ℕ → Option (List Lane.Node)
  | l,[] => some l
  | l,u::s =>
    match stepOne q l u with
    | none => none
    | some i => replay q (i::l) s

def output (m : List Lane.Node) (c : ℕ) : Bool :=
  match read m (c%65536) with
  | none => false
  | some i => Lane.check 20 9800 (summary c).value && carries (summary c) i

def verify (q : Plan) (bank : Bank) (b n u : ℕ) (s : List ℕ) : Bool :=
  match inputs bank b n u with
  | none => false
  | some l =>
    match replay q l s with
    | none => false
    | some m => (bank b).all (output (m.take s.length))

variable {q : Plan} {bank : Bank} {b n u : ℕ} {s : List ℕ}

theorem inputs_eq (bank : Bank) (b n u : ℕ) : inputs bank b n u = load bank b n u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have e : fetch bank b u = source bank b u := by simp only [fetch,source,read_eq]
    rw [inputs,load,e]
    cases source bank b u <;> simp [ih]

theorem replay_eq (q : Plan) (l : List Lane.Node) (s : List ℕ) :
    replay q l s = Packed.run q l s := by
  induction s generalizing l with
  | nil => rfl
  | cons u s ih =>
    have e : stepOne q l u = once q l u := by
      simp only [stepOne,once,read_eq]
      rfl
    rw [replay,Packed.run,e]
    cases once q l u <;> simp [ih]

theorem verify_eq (q : Plan) (bank : Bank) (b n u : ℕ) (s : List ℕ) :
    verify q bank b n u s = block q bank b n u s := by
  have e : output = reports := by
    funext l c
    simp only [output,reports,read_eq]
    rfl
  simp only [verify,block,inputs_eq,replay_eq,e]
  rfl

theorem link (h : verify q bank b n u s) : Link q bank b :=
  Packed.link (s:=s) (u:=u) (n:=n) ((verify_eq ..) ▸ h)

end Pages

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
