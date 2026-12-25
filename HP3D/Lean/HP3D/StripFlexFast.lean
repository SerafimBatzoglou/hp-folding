module

public import HP3D.StripFlexRateTable

/-! The shorter move and price checks give the same result for every block. -/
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

namespace Fast

def build (q : Plan) (c n u : ℕ) (i j : Lane.Node) : Option Lane.Node :=
  let p := frame c
  match stream p.h p.x n u with
  | none => none
  | some b =>
    if p.next false i.head && p.next true j.head then
      match alignFees (rate q c false) (rate q c true) i.value j.value with
      | none => none
      | some v =>
        if Lane.check 20 9800 b.seed && b.meets v then some ⟨p,joinedFee b v⟩ else none
    else none

theorem build_eq (q : Plan) (c n u : ℕ) (i j : Lane.Node) :
    build q c n u i j = Packed.build q (frame c) n u i j := by
  simp only [build,Packed.build,stream_eq,align_eq,fork]
  rfl

def stepOne (q : Plan) (l : List Lane.Node) (u : ℕ) : Option Lane.Node :=
  match Pages.read l (u%65536), Pages.read l ((u >>> 16)%65536) with
  | some i,some j => build q (u >>> 32) ((u >>> 68)%2048) (u >>> 79) i j
  | _,_ => none

def replay (q : Plan) : List Lane.Node → List ℕ → Option (List Lane.Node)
  | l,[] => some l
  | l,u::s =>
    match stepOne q l u with
    | none => none
    | some i => replay q (i::l) s

def verify (q : Plan) (bank : Bank) (b n u : ℕ) (s : List ℕ) : Bool :=
  match Pages.inputs bank b n u with
  | none => false
  | some l =>
    match replay q l s with
    | none => false
    | some m => (bank b).all (Pages.output (m.take s.length))

variable {q : Plan} {bank : Bank} {b n u : ℕ} {s : List ℕ}

theorem replay_eq (q : Plan) (l : List Lane.Node) (s : List ℕ) :
    replay q l s = Pages.replay q l s := by
  induction s generalizing l with
  | nil => rfl
  | cons u s ih =>
    have e : stepOne q l u = Pages.stepOne q l u := by
      simp only [stepOne,Pages.stepOne,build_eq]
      rfl
    rw [replay,Pages.replay,e]
    cases Pages.stepOne q l u <;> simp [ih]

theorem verify_eq (q : Plan) (bank : Bank) (b n u : ℕ) (s : List ℕ) :
    verify q bank b n u s = block q bank b n u s := by
  rw [← Pages.verify_eq]
  simp only [verify,Pages.verify,replay_eq]
  rfl

theorem link (h : verify q bank b n u s) : Link q bank b :=
  Packed.link (s:=s) (u:=u) (n:=n) ((verify_eq ..) ▸ h)

end Fast

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
