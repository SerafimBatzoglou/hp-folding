module
public import Ratio.PlanTime

/-! A finite-state policy reads a gap flag and the profile of the suffix,
chooses a move, and enters a new physical state. -/
@[expose] public section
namespace Ratio

structure Policy (A B : Type) where
  node : Flags → A
  push : Flag → A → A
  law : ∀ k w, node (k::w) = push k (node w)
  first : Site
  start : B
  act : B → Flag → A → B × Move
  last : B → Site

namespace Policy
open Cost
variable {A B : Type} (D : Policy A B)

def follow (b : B) : Flags → List Move × B
  | [] => ([],b)
  | k::ks =>
    let t := D.act b k (D.node ks)
    let rest := follow t.1 ks
    (t.2 :: rest.1, rest.2)

def plan (w : Flags) : Plan :=
  let p := D.follow D.start w
  ⟨D.first,p.1,D.last p.2⟩

def position (b : B) (ns : List ℕ) :=
  advance D.node (fun t k a => (D.act t k a).1) b ns

def query (b : B) (ns : List ℕ) (i : ℕ) : (B × Flag) × A :=
  ((D.position b ns i,flag (request ns i)),D.node ((ns.drop (i+1)).map flag))

def choice (q : (B × Flag) × A) := (D.act q.1.1 q.1.2 q.2).2

theorem position_cons (b : B) (n : ℕ) (ns : List ℕ) (i : ℕ) :
    D.position b (n::ns) (i+1) =
      D.position (D.act b (flag n) (D.node (ns.map flag))).1 ns i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold position at *
    rw [advance,ih]
    rfl

theorem indexed (b : B) (ns : List ℕ) :
    D.follow b (ns.map flag) =
      ((List.range ns.length).map (fun i => D.choice (D.query b ns i)),
       D.position b ns ns.length) := by
  induction ns generalizing b with
  | nil => rfl
  | cons n ns ih =>
    rw [List.map_cons,follow,ih,List.length_cons,List.range_succ_eq_map,List.map_cons,
      List.map_map,position_cons]
    simp only [query,Function.comp_def,position_cons,List.drop_succ_cons]
    rfl

variable [Fintype A] [Fintype B] {U : Type} {x : U → Bits} {s : U → List ℕ} {l r i : U → ℕ}

theorem position_time (h : Gaps x s) (j : Num x i) :
    Named x (fun u => D.position D.start (s u) (i u)) :=
  h.thread D.node D.push D.law _ D.start j

theorem query_time (h : Gaps x s) (j : Num x i) :
    Named x (fun u => D.query D.start (s u) (i u)) :=
  ((D.position_time h j).map₂ (h.get id (Writes.input _) j).flag Prod.mk).map₂
    ((h.drop j.succ).scan D.node D.push D.law) Prod.mk

theorem middle_time (h : Gaps x s) :
    Emit x (fun u => middle (D.plan ((s u).map flag)).moves (s u)) := by
  intro e
  let part := fun u i => ((D.choice (D.query D.start (s u) i)).steps (request (s u) i)).flatMap e
  have time : Writes x (fun u => collect (part u) (s u).length) := by
    apply Num.collect h.len (f := part)
    intro V g y j src ix
    exact ((D.query_time (h.via g src) ix).moves (h.get g src ix) D.choice) e
  apply time.congr
  intro u
  simp only [plan,indexed,middle_index,List.flatMap_assoc,collect,part]

theorem render_time (h : Parsed x l s r) :
    Emit x (fun u => delta ((D.plan ((s u).map flag)).render (l u) (s u) (r u))) := by
  have stop := (D.position_time h.gaps h.gaps.len).tail h.last D.last
  apply ((Emit.repeated h.first (-D.first)).append ((D.middle_time h.gaps).append stop)).congr
  intro u
  simp only [delta_plan,plan,indexed]

end Policy
end Ratio
