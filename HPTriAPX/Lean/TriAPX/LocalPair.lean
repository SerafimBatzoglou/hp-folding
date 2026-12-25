module
public import TriAPX.Floor

/-! A singleton pair of local markers. Selection uses the same scan
as on the walls. Interleaving is tested in either orientation. -/
@[expose] public section
namespace TriAPX
open Finset

structure LocalPair (w : Word) where
  u : Idx w
  v : Idx w
  left : u ∈ markers w
  right : v ∈ markers w
  order : u.val < v.val
  label : (block w u).card = (block w v).card

namespace LocalPair
variable {w : Word} {f : Fold w} {s : ℕ} (A B : LocalPair w)

def pool (f : Fold w) :=
  f.scan.filter fun e => root w e.1 = A.u ∧ root w e.2 = A.v

def select (f : Fold w) :=
  if h : (A.pool f).Nonempty then some (pickEdge _ h) else none

theorem selected {e : Edge w} (eq : A.select f = some e) : e ∈ A.pool f := by
  unfold select at eq
  split at eq
  · rename_i h
    obtain rfl := Option.some.inj eq
    exact (pickEdge_spec _ h).1
  contradiction

theorem hit : (A.pool f).Nonempty ↔ ∃ e, A.select f = some e := by
  unfold select
  split <;> simp_all

theorem in_blocks {e : Edge w} (h : e ∈ A.pool f) :
    e ∈ f.scan ∧ e ∈ f.contacts ∧ e.1 ∈ block w A.u ∧ e.2 ∈ block w A.v := by
  obtain ⟨a,b,c⟩ := mem_filter.mp h
  have ct := (f.scanned a).1
  obtain ⟨p,q,_⟩ := (f.mem_contacts (i := e.1) (j := e.2)).mp ct
  exact ⟨a,ct,mem_filter.mpr ⟨mem_hs.mpr p,b⟩,mem_filter.mpr ⟨mem_hs.mpr q,c⟩⟩

def straddles := Alternates Fin.val (A.u,A.v) (B.u,B.v)

def crosses := A.straddles B ∨ B.straddles A

theorem opposed (cap : Isolated w) (tail : Tailed w s)
    {a b : Edge w} (ha : a ∈ A.pool f) (hb : b ∈ B.pool f)
    (cross : A.crosses B) : f.page a ≠ f.page b := by
  obtain ⟨p,q,r⟩ := mem_filter.mp ha
  obtain ⟨t,u,v⟩ := mem_filter.mp hb
  rcases cross with c|c
  · apply f.marker_pages cap tail p t
    simpa only [straddles,Alternates,origin,q,r,u,v] using (show A.straddles B from c)
  apply Ne.symm
  apply f.marker_pages cap tail t p
  simpa only [straddles,Alternates,origin,q,r,u,v] using (show B.straddles A from c)

end LocalPair
end TriAPX
