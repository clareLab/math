module

public import B0193.Statements.Main

public section

namespace B0193

theorem axis_threshold : Statements.AxisThreshold := by
  intro p hp D _ m b hd I hi n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hi ((p : PadicInt p) ^ j * x.toAdd)
  have he := I.pow_mem hy (p ^ m)
  change (Multiplicative.ofAdd ((p : PadicInt p) ^ b * (↑p ^ j * x.toAdd)) ^ (p ^ m),
    y ^ (p ^ m)) ∈ I at he
  rw [hd, ← ofAdd_nsmul, nsmul_eq_mul, Nat.cast_pow] at he
  change (Multiplicative.ofAdd ((p : PadicInt p) ^ (m + b + j) * x.toAdd), (1 : D)) ∈ I
  rw [pow_add, pow_add, mul_assoc, mul_assoc]
  exact he

end B0193
