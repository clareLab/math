module

public import B0198.Criteria.Galois.Span

@[expose] public section

noncomputable section

namespace B0198.Criteria

open B0198.Twists

section Divisibility

variable {n : ℕ} {G : Type} {ρ : G → Module.End ℚ_[2] (Space n)} {Λ : AddSubgroup (Space n)}
  {T : Type} [AddCommGroup T] {act : G → T →+ T} {π : Λ →+ T} {k : ℕ}

theorem eq_of_pow_smul_eq {m : ℕ} {x y : Λ} (h : 2 ^ m • x = 2 ^ m • y) : x = y := by
  have e := congrArg Subtype.val h
  rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[2],
    ← Nat.cast_smul_eq_nsmul ℚ_[2]] at e
  exact Subtype.ext (smul_right_injective _ (Nat.cast_ne_zero.mpr (pow_ne_zero m two_ne_zero)) e)

theorem exists_eq_two_smul (h : IsReduction ρ Λ act π (k + 1)) (x : T) (hx : 2 ^ k • x = 0) :
    ∃ y, x = 2 • y := by
  obtain ⟨z, rfl⟩ := h.surjective x
  rw [← map_nsmul] at hx
  obtain ⟨w, hw⟩ := (h.ker _).mp hx
  refine ⟨π w, ?_⟩
  rw [← map_nsmul]
  congr 1
  apply eq_of_pow_smul_eq (m := k)
  rw [hw, smul_smul, ← pow_succ]

theorem exists_eq_pow_smul (h : IsReduction ρ Λ act π (k + 1)) {j : ℕ} (hj : j ≤ k + 1)
    (t : T) (ht : 2 ^ j • t = 0) : ∃ x, t = 2 ^ (k + 1 - j) • x := by
  obtain ⟨z, rfl⟩ := h.surjective t
  rw [← map_nsmul] at ht
  obtain ⟨w, hw⟩ := (h.ker _).mp ht
  refine ⟨π w, ?_⟩
  rw [← map_nsmul]
  congr 1
  apply eq_of_pow_smul_eq (m := j)
  rw [hw, smul_smul, ← pow_add, Nat.add_sub_cancel' hj]

theorem exists_eq_two_nsmul (h : IsReduction ρ Λ act π (k + 1)) {M : Space n ≃ₗ[ℚ_[2]] Space n}
    (hM : (Λ : Set (Space n)) = M '' integralPoints n) (f : T →+ T)
    (hf : ∀ x, 2 ^ k • f x = 0) : ∃ g : T →+ T, f = 2 • g := by
  obtain ⟨Φ, hΦ, eΦ⟩ := exists_lift h hM f
  have hhalf : ∀ x ∈ Λ, ((2 : ℚ_[2])⁻¹ • Φ) x ∈ Λ := by
    intro x hx
    have h0 : π (2 ^ k • ⟨Φ x, hΦ x hx⟩) = 0 := by
      rw [map_nsmul, eΦ ⟨x, hx⟩, hf]
    obtain ⟨w, hw⟩ := (h.ker _).mp h0
    have e : (⟨Φ x, hΦ x hx⟩ : Λ) = 2 • w :=
      eq_of_pow_smul_eq (m := k) (by rw [hw, smul_smul, ← pow_succ])
    have e2 : Φ x = w.1 + w.1 := by
      rw [← two_nsmul, ← AddSubgroup.coe_nsmul, ← e]
    change (2 : ℚ_[2])⁻¹ • Φ x ∈ Λ
    rw [e2, ← two_smul ℚ_[2], smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    exact w.2
  refine ⟨induced h _ hhalf, AddMonoidHom.ext fun t => ?_⟩
  obtain ⟨x, rfl⟩ := h.surjective t
  rw [← eΦ, AddMonoidHom.nsmul_apply, induced_apply, ← map_nsmul]
  congr 1
  refine Subtype.ext ?_
  rw [AddSubgroup.coe_nsmul]
  change Φ x.1 = 2 • ((2 : ℚ_[2])⁻¹ • Φ x.1)
  rw [two_nsmul, ← two_smul ℚ_[2], smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]

end Divisibility

end B0198.Criteria
