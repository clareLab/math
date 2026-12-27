module

public import B0168.PolynomialFamily

@[expose] public section

universe u

namespace B0168

open Module

variable {K : Type*} [Field K]
variable {Y : Type*} [AddCommGroup Y] [Module K Y]

theorem exists_existsSurjectiveTuple_sum_card {e : ℕ → K} (he : Function.Injective e)
    {ι : Type*} [Fintype ι] [FiniteDimensional K Y] {C : Type*} (S : Finset C)
    {Z : C → Type*} [∀ c, AddCommGroup (Z c)] [∀ c, Module K (Z c)]
    [∀ c, FiniteDimensional K (Z c)] {Θ : C → Type*} [∀ c, Nonempty (Θ c)]
    {P : ∀ c, Θ c → Y →ₗ[K] Z c} (hP : ∀ c, IsPolynomialPathConnected e (P c))
    (hH : ∀ W : Submodule K Y, ∃ T ⊆ S, (∀ c ∈ T, ∃ a, ∀ z, ∃ y ∈ W, P c a y = z) ∧
      finrank K W ≤ T.card) (n : ℕ) :
    ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (F : ι → V →ₗ[K] Y), B0090.JointlyInjective F → finrank K V = n →
      ∃ m : C → ℕ, (∀ c ∈ S, B0090.ExistsSurjectiveTuple F (P c) (m c)) ∧
        finrank K V ≤ ∑ c ∈ S, m c := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ F hF hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · exact ⟨0, fun c _ => B0090.ExistsSurjectiveTuple.zero, by simp [hn, h0]⟩
  · obtain ⟨i, hi⟩ := hF.exists_lt_finrank_range (t := 0) (by rw [mul_zero]; omega)
    obtain ⟨T, hTS, hT, hTd⟩ := hH (LinearMap.range (F i))
    have hrn := LinearMap.finrank_range_add_finrank_ker (F i)
    obtain ⟨m, hm, hmd⟩ := ih (finrank K (LinearMap.ker (F i))) (by omega)
      (LinearMap.ker (F i)) (B0090.restrictToKer F i) (hF.restrictToKer i) rfl
    refine ⟨fun c => m c + if c ∈ T then 1 else 0, fun c hc => ?_, ?_⟩
    · by_cases hcT : c ∈ T
      · simp only [hcT, ite_true]
        obtain ⟨b, hb⟩ := hT c hcT
        exact existsSurjectiveTuple_succ he (hP c) (hm c hc) hb
      · simp only [hcT, ite_false, add_zero]
        exact (hm c hc).of_restrictToKer
    · have hsum : ∑ c ∈ S, (m c + if c ∈ T then 1 else 0) = ∑ c ∈ S, m c + T.card := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.inter_eq_right.2 hTS,
          Finset.sum_const, smul_eq_mul, mul_one]
      rw [hsum]
      omega

end B0168
