module

public import HP3D.StripFlexDirectBids

/-! The primitive replay computes exactly the same Boolean for every plan, bank and command list. -/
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

namespace Direct
open Fast

noncomputable def node (q : Plan) (c n u : ℕ) (i j : Lane.Node) : Option Lane.Node :=
  let p := unpack c
  match runBids p.h p.x n u with
  | none => none
  | some b =>
    bif following p false i.head && following p true j.head then
      match adjust (rate q c false) (rate q c true) i.value j.value with
      | none => none
      | some v =>
        bif clean b.seed && enough b.pay v then some ⟨p,mx b.seed (Nat.shiftRight v 7350)⟩ else none
    else none

noncomputable def play (q : Plan) (l : List Lane.Node) (s : List ℕ) : Option (List Lane.Node) :=
  List.rec (motive:=fun _ => List Lane.Node → Option (List Lane.Node)) some
    (fun u _ ih t =>
      match page t (Nat.mod u 65536), page t (Nat.mod (Nat.shiftRight u 16) 65536) with
      | some i, some j =>
        match node q (Nat.shiftRight u 32) (Nat.mod (Nat.shiftRight u 68) 2048) (Nat.shiftRight u 79) i j with
        | none => none
        | some k => ih (k::t)
      | _,_ => none) s l

noncomputable def verifyShort (q : Plan) (bank : Bank) (b n u : ℕ) (s : List ℕ) : Bool :=
  match collect bank b n u with
  | none => false
  | some l =>
    match play q l s with
    | none => false
    | some m => (bank b).all (out (m.take s.length))

theorem node_eq (q : Plan) (c n u : ℕ) (i j : Lane.Node) :
    node q c n u i j = Fast.build q c n u i j := by
  simp only [node,Fast.build,runBids_eq,Bool.cond_eq_ite,following_eq,adjust_eq,clean_eq]
  rfl

theorem play_eq (q : Plan) (l : List Lane.Node) (s : List ℕ) :
    play q l s = Fast.replay q l s := by
  induction s generalizing l with
  | nil => rfl
  | cons u s ih =>
    change (match page l (u%65536), page l ((u >>> 16)%65536) with
      | some i, some j =>
        match node q (u >>> 32) ((u >>> 68)%2048) (u >>> 79) i j with
        | none => none
        | some k => play q (k::l) s
      | _,_ => none) = _
    rw [Fast.replay,Fast.stepOne,page_eq,page_eq]
    cases Pages.read l (u%65536) <;> cases Pages.read l ((u >>> 16)%65536) <;>
      simp only [node_eq,ih]
    rfl

theorem verify_eq (q : Plan) (bank : Bank) (b n u : ℕ) (s : List ℕ) :
    verifyShort q bank b n u s = block q bank b n u s := by
  rw [← Fast.verify_eq]
  simp only [verifyShort,Fast.verify,collect_eq,play_eq,out_eq]
  rfl

theorem link {q : Plan} {bank : Bank} {b n u : ℕ} {s : List ℕ}
    (h : verifyShort q bank b n u s) : Link q bank b :=
  Packed.link (s:=s) (u:=u) (n:=n) ((verify_eq ..) ▸ h)

end Direct

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
