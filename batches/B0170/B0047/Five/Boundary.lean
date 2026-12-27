module

public import B0047.Cut.Edges
public import B0047.Quantum.States

@[expose] public section

namespace B0047

def E5 : List ((Site5 ⊕ Party5) × (Site5 ⊕ Party5) × ℕ) :=
  [(.inl .a, .inr .A, 400), (.inl .b, .inr .B, 400), (.inl .c, .inr .C, 400),
    (.inl .d, .inr .D, 400), (.inl .e, .inr .E, 400), (.inl .f, .inr .F, 400),
    (.inl .g, .inl .a, 1), (.inl .g, .inl .b, 1), (.inl .g, .inl .c, 1), (.inl .g, .inl .d, 1),
    (.inl .g, .inl .e, 1), (.inl .g, .inl .f, 1)]

theorem weight5_eq : weight5 = edgeSum E5 10 := by
  funext u v
  rcases u with u | u <;> rcases v with v | v <;> cases u <;> cases v <;>
    norm_num [weight5, edgeSum, edgeW, E5, Party5.site]

def b5 (S : Finset Party5) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun W : Finset Site5 =>
    cutList E5 (W.disjSum S) + 10 * h5Nat W

theorem boundary5_eq (S : Finset Party5) : boundary5 S = (b5 S : ℝ) / 10 := by
  have h : ∀ W : Finset Site5, cutWeight weight5 (W.disjSum S) + bulk5 W =
      ((cutList E5 (W.disjSum S) + 10 * h5Nat W : ℕ) : ℝ) / 10 := by
    intro W
    rw [weight5_eq, cutWeight_edgeSum, bulk5_eq]
    push_cast
    ring
  unfold boundary5 minGeneralizedEntropy
  simp only [h]
  exact inf'_natCast_div _ (by norm_num)

theorem b5_values : b5 {.A, .B, .C} = 213 ∧ b5 {.A, .B, .D} = 263 ∧ b5 {.A, .B, .E} = 253 ∧
    b5 {.A, .C, .D} = 243 ∧ b5 {.A, .D, .E} = 263 ∧ b5 {.B, .C, .E} = 263 ∧
    b5 {.B, .D, .E} = 253 ∧ b5 {.A, .B} = 182 ∧ b5 {.A, .C} = 182 ∧ b5 {.A, .D} = 212 ∧
    b5 {.B, .C} = 192 ∧ b5 {.B, .E} = 232 ∧ b5 {.D, .E} = 262 ∧ b5 {.A, .B, .C, .D} = 252 ∧
    b5 {.A, .B, .C, .E} = 242 ∧ b5 {.A, .B, .D, .E} = 212 := by
  decide +kernel

theorem ineq5Left_boundary5 : ineq5Left boundary5 = 982 / 5 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := b5_values
  simp only [ineq5Left, boundary5_eq, h1, h2, h3, h4, h5, h6, h7]
  norm_num

theorem ineq5Right_boundary5 : ineq5Right boundary5 = 984 / 5 := by
  obtain ⟨-, -, -, -, -, -, -, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := b5_values
  simp only [ineq5Right, boundary5_eq, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  norm_num

end B0047
