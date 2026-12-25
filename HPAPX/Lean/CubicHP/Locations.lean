module

public import CubicHP.Extraction

/-! Packet references for outer coding. None denotes AC. Each of
    the two endpoint streams uses the same reference on its strand. -/
@[expose] public section
namespace CubicHP
open Spell

abbrev StrandPacket (g M : ℕ) := Option Side × Fin g × Fin M
abbrev StreamPacket (g M : ℕ) := Bool × StrandPacket g M

namespace Graph
variable {g M w : ℕ} (G : Graph g) (name : Vertex → Name M w)

def strandNumber (s : Option Side) (e : Fin g) :=
  match s with
  | none => 2*g+e.val
  | some t => dataIndex t e

theorem strandNumber_inj {s t : Option Side} {e d : Fin g}
    (h : strandNumber s e = strandNumber t d) : s = t ∧ e = d := by
  rcases s with _|(_|_) <;> rcases t with _|(_|_) <;>
    simp only [strandNumber,dataIndex] at h <;> try omega
  all_goals exact ⟨rfl,Fin.ext (by omega)⟩

def endpoint (G : Graph g) (s : Option Side) (e : Fin g) (last : Bool) : Vertex :=
  match s, last with
  | none, false => .A (G.ac e).1
  | none, true => .C (G.ac e).2
  | some .AB, false => .A (G.ab e).1
  | some .AB, true => .B (G.ab e).2
  | some .BC, false => .B (G.bc e).1
  | some .BC, true => .C (G.bc e).2

def vertexAt (p : StreamPacket g M) := G.endpoint p.2.1 p.2.2.1 p.1

def packetId (pos : 0 < w) (p : StrandPacket g M) : Idx (G.word name) :=
  match p.1 with
  | none => G.firstId name pos p.2
  | some side => G.dataId name side p.2

def site (pos : 0 < w) (f : Fold (G.word name)) (p : StrandPacket g M) :=
  f.pos (G.packetId name pos p)

def program (s : Option Side) (e : Fin g) :=
  match s with
  | none => G.acStrand name e
  | some side => G.dataStrand name side e

def visitNo (s : Option Side) (e : Fin g) (i : ℕ) :=
  match s with
  | none => firstVisit (G.plan name e) (K w*i)
  | some _ => K w*i

theorem visitNo_inj (s : Option Side) (e : Fin g) : Function.Injective (G.visitNo name s e) := by
  intro i j eq
  apply Nat.eq_of_mul_eq_mul_left (K_pos w)
  cases s with
  | none => exact (firstVisit_mono (G.plan name e)).injective eq
  | some t => exact eq

theorem packetId_occurs (pos : 0 < w) (s : Option Side) (e : Fin g) (i : Fin M) :
    Occurs (G.packetId name pos (s,e,i)) (strandNumber s e) (G.program name s e)
      (G.visitNo name s e i.val) := by
  cases s with
  | none => exact G.firstId_occurs name pos (e,i)
  | some t => exact G.dataId_ref name t (e,i)

theorem packetId_inj (pos : 0 < w) : Function.Injective (G.packetId name pos) := by
  rintro ⟨s,e,i⟩ ⟨t,d,j⟩ eq
  have a := G.packetId_occurs name pos s e i
  have b := G.packetId_occurs name pos t d j
  rw [eq] at a
  obtain ⟨idx,_,num⟩ := a.unique b
  obtain ⟨rfl,rfl⟩ := strandNumber_inj idx
  obtain rfl := Fin.ext (G.visitNo_inj name s e num)
  rfl

theorem site_inj (pos : 0 < w) (f : Fold (G.word name)) :
    Function.Injective (G.site name pos f) := f.unique.comp (G.packetId_inj name pos)

end Graph
end CubicHP
