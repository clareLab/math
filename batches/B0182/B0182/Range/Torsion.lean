module

public import B0182.Range.CyclicExtension
public import B0182.Range.Main

@[expose] public section

namespace B0182

theorem abramovStrongInversePrimeRange : Statements.AbramovStrongInversePrimeRange :=
  abramovStrongInversePrimeRange_of_abramovPrimeField abramovPrimeField

theorem abramovTorsion : Statements.AbramovTorsion := by
  intro m k _ hk
  refine ⟨abramovTorsion_necessary m k hk, ?_⟩
  intro h
  by_cases hk' : k = 1
  · subst k
    exact fun X _ _ μ hs he ho => isAbramov_one_of_isSystem m hs he ho
  obtain ⟨hsq, hb⟩ := h.resolve_left hk'
  have ht (x : ℕ →₀ ZMod m) : m • x = 0 := by
    ext i
    simp
  refine (abramovBoundedExponent _ ⟨m, NeZero.pos m, ht⟩ k (by omega)).2 ?_
  intro p hp hi
  have hd := dvd_of_primary_infinite hp ht hi
  refine ⟨(Set.finite_singleton 0).subset ?_, hb p hp hd⟩
  rintro _ ⟨x, ⟨n, hn⟩, rfl⟩
  have h₁ : p ^ n • p • x = 0 := by rw [smul_comm, hn, smul_zero]
  have h₂ : (m / p) • p • x = 0 := by rw [← mul_smul, Nat.div_mul_cancel hd, ht]
  have hu := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h₁)
    (addOrderOf_dvd_of_nsmul_eq_zero h₂)
  rw [(coprime_div_of_squarefree hsq hp hd).pow_left n, Nat.dvd_one] at hu
  exact AddMonoid.addOrderOf_eq_one_iff.1 hu

theorem strongInverseTorsion : Statements.StrongInverseTorsion :=
  strongInverseTorsion_of_abramovTorsion abramovTorsion

end B0182
