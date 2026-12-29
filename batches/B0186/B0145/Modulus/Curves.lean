module

public import B0145.Modulus.CurvePiece
public import B0145.Modulus.Trim
public import B0145.Modulus.Bounds

@[expose] public section

namespace B0145.Modulus

open Module Polynomial B0038

universe u

noncomputable section

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

theorem finrank_ker_mul_le (F G : Module.End k V) :
    finrank k (LinearMap.ker (F * G)) ≤
      finrank k (LinearMap.ker F) + finrank k (LinearMap.ker G) := by
  rw [Module.End.mul_eq_comp]
  exact finrank_ker_comp_le G F

theorem finrank_ker_ev2_prod_le (T U : Module.End k V) (Nb ρ : ℕ) (hρ : rk (comm T U) ≤ ρ)
    {ι : Type*} (u : ι → k[X][X]) (S : Finset ι)
    (hbox : ∀ S' ⊆ S, BoxLE Nb (∏ i ∈ S', u i)) :
    finrank k (LinearMap.ker (ev2 T U (∏ i ∈ S, u i))) ≤
      ∑ i ∈ S, finrank k (LinearMap.ker (ev2 T U (u i))) + S.card * (Nb * (Nb + 1) ^ 4 * ρ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, ev2_one, Module.End.one_eq_id, LinearMap.ker_id, finrank_bot]
    exact Nat.zero_le _
  | insert a S ha ih =>
    have ih' := ih fun S' hS' => hbox S' (hS'.trans (Finset.subset_insert a S))
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hua : BoxLE Nb (u a) := by
      have := hbox {a} (by simp)
      rwa [Finset.prod_singleton] at this
    have hS : BoxLE Nb (∏ i ∈ S, u i) := hbox S (Finset.subset_insert a S)
    have h1 := finrank_ker_le_add_rk_sub (ev2 T U (u a * ∏ i ∈ S, u i))
      (ev2 T U (u a) * ev2 T U (∏ i ∈ S, u i))
    have h2 := rk_ev2_mul_sub_le T U hua hS
    rw [rk_sub_comm] at h2
    have h3 := finrank_ker_mul_le (ev2 T U (u a)) (ev2 T U (∏ i ∈ S, u i))
    have h4 : Nb * (Nb + 1) ^ 4 * rk (comm T U) ≤ Nb * (Nb + 1) ^ 4 * ρ :=
      Nat.mul_le_mul_left _ hρ
    have e : (S.card + 1) * (Nb * (Nb + 1) ^ 4 * ρ) =
        S.card * (Nb * (Nb + 1) ^ 4 * ρ) + Nb * (Nb + 1) ^ 4 * ρ := by ring
    omega

theorem finrank_ker_shearX_pow_le (A B : Module.End k V) (D m : ℕ) (ρ kA : ℕ)
    (hρ : rk (comm A B) ≤ ρ) (hkA : finrank k (LinearMap.ker A) ≤ kA) :
    finrank k (LinearMap.ker (ev2 (A - B ^ D) B ((C X + X ^ D) ^ m))) ≤
      m * kA + m * ((m * (D + 1)) * (m * (D + 1) + 1) ^ 4 * ρ) := by
  have h1 := finrank_ker_le_add_rk_sub (ev2 (A - B ^ D) B ((C X + X ^ D) ^ m))
    (ev2 (A - B ^ D) B (C X + X ^ D) ^ m)
  have h2 := rk_ev2_pow_sub_le (A - B ^ D) B (boxLE_shearX D) m
  rw [comm_shear] at h2
  rw [ev2_shearX, sub_add_cancel] at h1
  have h3 := finrank_ker_pow_le A m
  have h4 : m * finrank k (LinearMap.ker A) ≤ m * kA := Nat.mul_le_mul_left _ hkA
  have h5 : m * ((m * (D + 1)) * (m * (D + 1) + 1) ^ 4 * rk (comm A B)) ≤
      m * ((m * (D + 1)) * (m * (D + 1) + 1) ^ 4 * ρ) := by gcongr
  rw [ev2_shearX, sub_add_cancel] at h2
  omega

theorem finrank_ker_X_pow_le (A B : Module.End k V) (D m kB : ℕ)
    (hkB : finrank k (LinearMap.ker B) ≤ kB) :
    finrank k (LinearMap.ker (ev2 (A - B ^ D) B ((X : k[X][X]) ^ m))) ≤ m * kB := by
  rw [ev2_X_pow]
  exact (finrank_ker_pow_le B m).trans (Nat.mul_le_mul_left _ hkB)

end

end B0145.Modulus
