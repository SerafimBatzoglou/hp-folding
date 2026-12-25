module

public import HP3D.StripFlexLookupChart

/-! Bounded list traversal and primitive sheet selection agree with Direct for all
inputs, including short lists, damaged commands and invalid references. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Lookup
open Burst Burst.Lane Direct HP3D.Wide

/-- Skip one page. A short page returns the empty list. -/
noncomputable def jump {α : Type} (l : List α) : List α :=
  List.casesOn (motive:=fun _ => List α) l [] fun _ l =>
   List.casesOn (motive:=fun _ => List α) l [] fun _ l =>
    List.casesOn (motive:=fun _ => List α) l [] fun _ l =>
     List.casesOn (motive:=fun _ => List α) l [] fun _ l =>
      List.casesOn (motive:=fun _ => List α) l [] fun _ l =>
       List.casesOn (motive:=fun _ => List α) l [] fun _ l =>
        List.casesOn (motive:=fun _ => List α) l [] fun _ l =>
         List.casesOn (motive:=fun _ => List α) l [] fun _ l =>
          List.casesOn (motive:=fun _ => List α) l [] fun _ l =>
           List.casesOn (motive:=fun _ => List α) l [] fun _ l =>
            List.casesOn (motive:=fun _ => List α) l [] fun _ l =>
             List.casesOn (motive:=fun _ => List α) l [] fun _ l =>
              List.casesOn (motive:=fun _ => List α) l [] fun _ l =>
               List.casesOn (motive:=fun _ => List α) l [] fun _ l =>
                List.casesOn (motive:=fun _ => List α) l [] fun _ l =>
                 List.casesOn (motive:=fun _ => List α) l [] fun _ l =>
                  l

noncomputable def page {α : Type} (l : List α) (n : ℕ) : Option α :=
  Nat.rec (motive:=fun _ => List α → Option α) (fun a => a[Nat.mod n 16]?)
    (fun _ ih a => ih (jump a)) (Nat.div n 16) l

noncomputable def collect (bank : Bank) (b n : ℕ) : ℕ → Option (List Lane.Node) :=
  Nat.rec (motive:=fun _ => ℕ → Option (List Lane.Node)) (fun _ => some [])
    (fun _ ih u =>
      let j := Nat.mod (Nat.shiftRight u 12) 1048576
      bif Nat.ble (Nat.add j 1) b then
        match page (bank j) (Nat.mod u 4096) with
        | none => none
        | some i => (ih (Nat.shiftRight u 32)).map (brief i::·)
      else none) n

noncomputable def out (m : List Lane.Node) (c : ℕ) : Bool :=
  match page m (Nat.mod c 65536) with
  | none => false
  | some i => Direct.clean (brief c).value && carries (brief c) i

def width (u : ℕ) :=
  bif Nat.ble (Nat.mod u 512) 393 then 25 else Packed.bits u

def ordinary (h : Tape) (x : Bool) (u : ℕ) : Option Lane.Bid :=
  let k := Nat.mod u 512
  bif Nat.ble k 349 then
    let s := chart k
    let v := Nat.mod h.v (Nat.pow 2 s.n)
    bif Nat.ble s.n h.n && Nat.beq (Nat.mod v (Nat.pow 2 s.shift)) 0 && s.bits.testBit (Nat.div v (Nat.pow 2 s.shift)) then
      let r := Nat.mod (Nat.shiftRight u 9) 65536
      some ⟨Nat.shiftLeft (Nat.sub (Nat.add r 753664) (Nat.mul 1200 s.n)) (Nat.mul 21 (Nat.add (Nat.mul 350 s.n) k)),
        Nat.add (s.get x) (Nat.mul (Nat.add r 230576) (Lane.units 20 350))⟩
    else none
  else Packed.decode h x u

noncomputable def runBids (h : Tape) (x : Bool) (n : ℕ) : ℕ → Option Lane.Bid :=
  Nat.rec (motive:=fun _ => ℕ → Option Lane.Bid) (fun _ => some Lane.Bid.empty)
    (fun _ ih u => match ordinary h x u with
    | none => none
    | some b => (ih (Nat.shiftRight u (width u))).map (joinBid b)) n

noncomputable def node (q : Plan) (c n u : ℕ) (i j : Lane.Node) : Option Lane.Node :=
  let p := unpack c
  match runBids p.h p.x n u with
  | none => none
  | some b =>
    bif following p false i.head && following p true j.head then
      match adjust (Fast.rate q c false) (Fast.rate q c true) i.value j.value with
      | none => none
      | some v =>
        bif Direct.clean b.seed && Direct.enough b.pay v then some ⟨p,mx b.seed (Nat.shiftRight v 7350)⟩ else none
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

noncomputable def verify (q : Plan) (bank : Bank) (b n u : ℕ) (s : List ℕ) : Bool :=
  match collect bank b n u with
  | none => false
  | some l =>
    match play q l s with
    | none => false
    | some m => (bank b).all (out (m.take s.length))

theorem jump_eq {α : Type} (l : List α) : jump l = l.drop 16 := by
  iterate 16
    cases l
    · rfl
    rename_i a l
  rfl

theorem page_eq {α : Type} (l : List α) (n : ℕ) : page l n = Direct.page l n := by
  simp only [page,Direct.page,jump_eq]

theorem collect_eq (bank : Bank) (b n u : ℕ) :
    collect bank b n u = Direct.collect bank b n u := by
  simp only [collect,Direct.collect,page_eq]
  rfl

theorem out_eq : out = Direct.out := by
  funext m c
  simp only [out,Direct.out,page_eq]
  rfl

theorem width_eq (u : ℕ) : width u = Packed.bits u := by
  simp only [width,Bool.cond_eq_ite,Nat.ble_eq]
  split
  · rename_i h
    have e : Lane.key u < 394 := Nat.lt_succ_of_le h
    rw [Packed.bits,ite_eq_left e]
  rfl

theorem ordinary_eq (h : Tape) (x : Bool) (u : ℕ) :
    ordinary h x u = Direct.usualBid h x u := by
  simp only [ordinary,Direct.usualBid,Bool.cond_eq_ite,Nat.ble_eq]
  split
  · rename_i h
    rw [same (Nat.lt_succ_of_le h)]
  rfl

theorem run_eq (h : Tape) (x : Bool) (n u : ℕ) :
    runBids h x n u = Direct.runBids h x n u := by
  simp only [runBids,Direct.runBids,ordinary_eq,width_eq]
  rfl

theorem node_eq (q : Plan) (c n u : ℕ) (i j : Lane.Node) :
    node q c n u i j = Direct.node q c n u i j := by
  simp only [node,Direct.node,run_eq]
  rfl

theorem play_eq (q : Plan) (l : List Lane.Node) (s : List ℕ) :
    play q l s = Direct.play q l s := by
  simp only [play,Direct.play,page_eq,node_eq]
  rfl

theorem verify_eq (q : Plan) (bank : Bank) (b n u : ℕ) (s : List ℕ) :
    verify q bank b n u s = block q bank b n u s := by
  rw [← Direct.verify_eq]
  simp only [verify,Direct.verifyShort,collect_eq,play_eq,out_eq]
  rfl

theorem link {q : Plan} {bank : Bank} {b n u : ℕ} {s : List ℕ}
    (h : verify q bank b n u s) : Link q bank b :=
  Packed.link (s:=s) (u:=u) (n:=n) ((verify_eq ..) ▸ h)

end HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Lookup
