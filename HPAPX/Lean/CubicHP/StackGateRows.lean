module

public import CubicHP.StackRowParts

/-! The logical preamble and six comparison rows at each bit of each packet. -/
@[expose] public section
namespace CubicHP.Machine.Stack.Weave

open NPComplete.CookLevin Slices Spell
variable {U R : Type} {k : U → R} {x : U → Tape} {d : U → Plan}

def gate (a : Gate) := pairBits [a.hit] (unary a.width)
def logical (k : U → R) (x : U → Tape) (l : U → List Gate) :=
  Table k x (fun u => (l u).map gate)

theorem gates {M w : U → ℕ} (a : Count k x M) (b : Count k x w)
    (test : ∀ u, Fin (M u) → Fin (w u) → Fin 6 → Bool)
    (bits : ∀ (W : Type) (f : W → U) (z : W → Tape)
        (p : ∀ s, Fin (M (f s))) (j : ∀ s, Fin (w (f s))),
        Fast (fun s => k (f s)) z (fun s => x (f s)) →
        Count (fun s => k (f s)) z (fun s => (p s).val) →
        Count (fun s => k (f s)) z (fun s => (j s).val) →
        Selects (fun s => k (f s)) z (fun s => test (f s) (p s) (j s))) :
    logical k x (fun u => schedule (test u)) := by
  unfold logical schedule packet
  simp only [List.map_flatMap,List.map_append,List.map_ofFn,Function.comp_def]
  apply Table.blocks a
  intro W f z p src idx
  apply Table.append (show Table _ _ (fun _ => preamble.map gate) from Fast.const _ _ _)
  apply Table.blocks (src.trans (b.pull f))
  intro V r y j base num
  have h := bits V (f ∘ r) y (fun v => p (r v)) j (base.trans (src.pull r))
    (base.trans (idx.pull r)) num
  exact h (fun _ q => tableBits (List.ofFn fun i => gate ⟨2,q i⟩)) fun _ => Fast.const _ _ _

variable {e : ∀ u, Fin (d u).graph.n}

theorem active (t : Tags k x d) (c : Count k x (fun u => (e u).val))
    (s : Option Side) (h : Bool → Bool → Fin 6 → Bool) :
    logical k x (fun u => schedule (fun (p : Fin (d u).M) (j : Fin (d u).w) =>
      h ((d u).tag s false (e u,p) j) ((d u).tag s true (e u,p) j))) := by
  apply gates t.packets t.width
  intro W f z p j src idx num
  have read (v : Bool) := t.letter W f z (fun w => (e (f w),p w)) j s v src
    ⟨src.trans (c.pull f),idx⟩ num
  exact ((Selects.bit (read false)).pair (Selects.bit (read true))).map fun q => h q.1 q.2

theorem supplyPlanRows (t : Tags k x d) (c : Count k x (fun u => (e u).val)) :
    logical k x (fun u => (d u).graph.edges.plan (d u).name (e u)) :=
  active t (e := e) c none supplyHit

end CubicHP.Machine.Stack.Weave
