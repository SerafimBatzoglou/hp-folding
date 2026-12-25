module

public import FccHP.LayoutHeader

/-! One uniform polynomial-time single-tape machine emits the complete dimension prefix. -/
@[expose] public section
namespace FccHP.Layout
open Source Verifier Protect NPComplete.CookLevin
open Format (Data)
variable {D : Source.Device} {d r k n m t : ℕ} {X Y : Type}

open Scan Polynomial

theorem prefix_spec (s n m : Polynomial ℕ) :
    Nonempty (Stream.Spec (fun x => header (s.eval x.2.length) (n.eval x.2.length)
      (m.eval x.2.length))) := by
  obtain ⟨x,hx,ex⟩ := numeric true s
  obtain ⟨y,hy,ey⟩ := numeric true (s+n+1)
  obtain ⟨z,hz,ez⟩ := numeric true (s+n+m+C 2)
  obtain ⟨l,hl,el⟩ := numeric true (s+n+m+C 3)
  refine ⟨⟨l,markers x y z,by omega,?_,?_,?_⟩⟩
  · simp only [markers,miss,Machine.width]; omega
  · intro u a
    simp [Machine.answer,el,header_length]
  intro u a i h
  rw [header_length] at h
  rw [marks,bit_header _ _ _ _ h,ex,ey,ez]
  simp

variable {P : Source.Problem} (A : Algorithm P)

def pre (x : Format.Input) := header x.t x.n x.m

theorem remainder (x : Format.Input) : x.pack =
    pre x ++ (Format.body x.t x.n x.m).write x.data := by
  simp only [Format.Input.pack,pre,header,List.append_assoc]
  rfl

theorem generated :
    Nonempty (TM0ComputableInPolyTime id id (fun u => pre (A.input u))) := by
  obtain ⟨g⟩ := prefix_spec (A.length+1) (gatePoly A) (A.L+A.T)
  refine ⟨TM0ComputableInPolyTime.congr_map (eb := id) ?_ g.unary⟩
  intro u
  obtain ⟨p,q,t⟩ := dimensions A u
  rw [pre,p,q,t]

end FccHP.Layout
