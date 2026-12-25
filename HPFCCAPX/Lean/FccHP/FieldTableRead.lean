module

public import FccHP.FieldTableWrite

/-! Extract a value by unary field rank in the computed tape. The two table offsets and the product-index order are explicit. -/
@[expose] public section
namespace FccHP.FieldTable
open Port (endpoint Fast)
open Program NPComplete.CookLevin Coding Tower QuadraticAlgebra
open Format (Input)
open Column (reindex Read Family)
open Scan (cell flag)
open Iterate (Number)
open Format (Data unaries)
variable {S X : Type} {src a b : S → Data} {i j k m n : S → ℕ} {N M K A B D : ℕ} {v l : S → ℕ} {T W : ℕ} {R : ℚ}
variable {r : ℕ} {L : ∀ s, Level (k s)}

theorem result (L : Level K) (b : Bool) (x y : L.F) :
    Access.get (matrix L b) (idOf L y + size K * idOf L x) = idOf L (combine L b x y) := by
  have h := Access.read (cell L b) [] (finProdFinEquiv (L.number.symm x,L.number.symm y))
  rw [List.append_nil] at h
  exact h.trans (by simp only [cell,Equiv.symm_apply_apply,Equiv.apply_symm_apply,idOf])

theorem matrices (p : Value src (fun s => size (k s)))
    (h : Output src (fun s => matrix (L s) false ++ matrix (L s) true)) (b : Bool) :
    Output src (fun s => matrix (L s) b) := by
  have t : Value src (fun s => (matrix (L s) false).length) :=
    (GateTape.boundary h (p.mul p)).congr fun _ => Access.endOf _ _
  cases b
  · exact (h.take t).congr fun _ => List.take_left
  exact (h.drop t).congr fun _ => List.drop_left

theorem read (h : Output src (fun s => data (L s))) : Ops src L := by
  unfold data at h
  obtain ⟨p,q⟩ := GateTape.pass h
  obtain ⟨v,q⟩ := GateTape.pass q
  obtain ⟨w,q⟩ := GateTape.pass q
  obtain ⟨m,q⟩ := GateTape.pass q
  refine ⟨p,v,w,m,?_⟩
  intro X r g u b x y f d
  have a := GateTape.post (matrices (L := L) p q b) g u
  exact (GateTape.read a (Value.add d ((reindex p g u).mul f))).congr fun _ => result _ _ _ _

end FccHP.FieldTable
