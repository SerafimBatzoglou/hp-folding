module

public import CubicHP.Streams

/-! Mixed-radix child numbering and first-packet references. -/
@[expose] public section
namespace CubicHP.Code
variable {g n L M q : ℕ} {α β : Type}

def number (x : StreamPacket g n × Fin q) : StreamPacket g (n*q) :=
  (x.1.1,x.1.2.1,x.1.2.2.1,finProdFinEquiv (x.1.2.2.2,x.2))

theorem number_inj : Function.Injective (number (g := g) (n := n) (q := q)) := by
  rintro ⟨⟨a,b,c,d⟩,i⟩ ⟨⟨e,r,s,t⟩,j⟩ eq
  simp only [number,Prod.mk.injEq,Equiv.apply_eq_iff_eq] at eq
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := eq
  rfl

def grow (u : Vertex → Fin n → α) (γ : α × Fin q → β) (v : Vertex) (j : Fin (n*q)) :=
  let t := finProdFinEquiv.symm j
  γ (u v t.1,t.2)

def symbol (G : Graph g) (u : Vertex → Fin n → α) (x : StreamPacket g n) :=
  u (G.vertexAt x) x.2.2.2

theorem number_symbol (G : Graph g) (u : Vertex → Fin n → α) (γ : α × Fin q → β)
    (x : StreamPacket g n × Fin q) :
    symbol G (grow u γ) (number x) = (γ ∘ key (symbol G u)) x := by
  simp only [symbol,grow,number,Equiv.symm_apply_apply]
  rfl

theorem number_tag (G : Graph g) (x y : StreamPacket g n × Fin q)
    (eq : key G.tag x = key G.tag y) : G.tag (number x) = G.tag (number y) := by
  simp only [key,Graph.tag,Prod.mk.injEq] at eq
  exact Prod.ext eq.1.1 (congrArg finProdFinEquiv (Prod.ext eq.1.2 eq.2))

def first (h : n*L=M) (p : 0 < L) (i : Fin n) : Fin M :=
  ⟨i.val*L,h ▸ Nat.mul_lt_mul_of_pos_right i.isLt p⟩

theorem first_inj (h : n*L=M) (p : 0 < L) : Function.Injective (first h p) :=
  fun _ _ eq => Fin.ext (Nat.eq_of_mul_eq_mul_right p (congrArg Fin.val eq))

theorem first_one (i : Fin n) : first (Nat.mul_one n) Nat.one_pos i = i :=
  Fin.ext (Nat.mul_one _)

end CubicHP.Code
