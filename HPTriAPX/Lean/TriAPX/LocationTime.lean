module
public import TriAPX.TripleRead

/-! Signed-site arithmetic, adjacency and random access to a point
of the walk. The programs do not require injectivity to run. -/
@[expose] public section
namespace TriAPX.Program
open CubicHP.Machine CubicHP.Machine.Stack CubicHP.Amplify Patch Finset Formula
variable {U V R : Type} {k : U → R} {x : U → Tape}

structure Location (k : U → R) (x : U → Tape) (a : U → Site) : Prop where
  hor : Signed k x (fun u => (a u).1)
  ver : Signed k x (fun u => (a u).2)

theorem Signed.lt {a b : U → ℤ} (h : Signed k x a) (g : Signed k x b) :
    Check k x (fun u => a u < b u) :=
  (Check.lt (.const _ _ 0) (g.sub h).pos).iff fun _ => by omega

theorem Signed.eq {a b : U → ℤ} (h : Signed k x a) (g : Signed k x b) :
    Check k x (fun u => a u = b u) :=
  ((h.lt g).or (g.lt h)).opposite.iff fun _ => by omega

namespace Location
variable {a b : U → Site}

theorem const (k : U → R) (x : U → Tape) (a : Site) : Location k x (fun _ => a) :=
  ⟨.const _ _ _,.const _ _ _⟩

theorem pull (h : Location k x a) {f : V → U} {z : V → Tape}
    (src : Fast (fun v => k (f v)) z (fun v => x (f v))) :
    Location (fun v => k (f v)) z (fun v => a (f v)) :=
  ⟨h.hor.pull src,h.ver.pull src⟩

theorem congr (h : Location k x a) (e : ∀ u, a u = b u) : Location k x b := funext e ▸ h

theorem add (h : Location k x a) (g : Location k x b) :
    Location k x (fun u => a u+b u) := ⟨h.hor.add g.hor,h.ver.add g.ver⟩

theorem sub (h : Location k x a) (g : Location k x b) :
    Location k x (fun u => a u-b u) := ⟨h.hor.sub g.hor,h.ver.sub g.ver⟩

theorem flip (h : Location k x a) :
    Location k x (fun u => -a u) := ⟨h.hor.flip,h.ver.flip⟩

theorem eq (h : Location k x a) (g : Location k x b) : Check k x (fun u => a u = b u) :=
  ((h.hor.eq g.hor).and (h.ver.eq g.ver)).iff fun _ => Prod.ext_iff.symm

theorem adj (h : Location k x a) (g : Location k x b) :
    Check k x (fun u => Adj (a u) (b u)) := by
  have t := Check.fixed (I := ↥dirs) (fun u d => b u - a u = d.val)
    (fun d => (g.sub h).eq (.const k x d.val))
  exact t.iff fun _ => ⟨fun ⟨d,e⟩ => show _ ∈ dirs from e.symm ▸ d.property, fun p => ⟨⟨_,p⟩,rfl⟩⟩

end Location

def Positions (k : U → R) (x : U → Tape) {w : U → Word} (p : ∀ u, Idx (w u) → Site) :=
  ∀ (W : Type) (f : W → U) (z : W → Tape) (j : ∀ y, Idx (w (f y))),
    Fast (fun y => k (f y)) z (fun y => x (f y)) →
    Count (fun y => k (f y)) z (fun y => (j y).val) →
    Location (fun y => k (f y)) z (fun y => p (f y) (j y))

end TriAPX.Program
