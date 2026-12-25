module

public import B0127.Halting.GameSystem
public import B0127.Positivity.Trace
public import MIPRE.Foundations.TracialCommuting

@[expose] public section

namespace B0127

open B0060 B0060.Statements FreeStarAlgebra
open scoped ComplexOrder

universe u

variable {n k : ℕ} {G : MIPRE.SynchronousGame (Fin n) (Fin k)}

theorem re_trace_eq_zero_of_value_eq_one (S : MIPRE.CommutingStrategy G) (hS : S.value = 1)
    {x y : Fin n} {a b : Fin k} (hμ : 0 < G.μ x y) (hD : G.D x y a b = false) :
    (S.τ (S.P.M x a * S.P.M y b)).re = 0 := by
  set r : Fin n → Fin n → Fin k → Fin k → ℝ := fun x y a b =>
    (S.τ (S.P.M x a * S.P.M y b)).re with hr_def
  have hr : ∀ x y a b, 0 ≤ r x y a b := fun x y a b =>
    S.τ.re_nonneg_mul (S.P.selfAdjoint x a) (S.P.projective x a) (S.P.selfAdjoint y b)
      (S.P.projective y b)
  have hsum : ∀ x y, ∑ a, ∑ b, r x y a b = 1 := fun x y => by
    have h1 : ∑ a, ∑ b, S.τ (S.P.M x a * S.P.M y b) = 1 := by
      calc ∑ a, ∑ b, S.τ (S.P.M x a * S.P.M y b) = ∑ a, S.τ (S.P.M x a * ∑ b, S.P.M y b) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum, map_sum]
        _ = S.τ (∑ a, S.P.M x a) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [S.P.normalized, mul_one]
        _ = 1 := by rw [S.P.normalized, S.τ.map_one]
    have h2 := congrArg Complex.re h1
    simpa [hr_def, Complex.re_sum] using h2
  have hval : ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 1 else 0) * r x y a b = 1 := hS
  have hA : ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * r x y a b = 1 := by
    simp_rw [← Finset.mul_sum, hsum, mul_one, G.μ_sum_one]
  have hzero : ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 0 else 1) * r x y a b = 0 := by
    calc ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * (if G.D x y a b then 0 else 1) * r x y a b
        = ∑ x, ∑ y, ∑ a, ∑ b, (G.μ x y * r x y a b -
            G.μ x y * (if G.D x y a b then 1 else 0) * r x y a b) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
            Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          split_ifs <;> ring
      _ = 1 - 1 := by simp only [Finset.sum_sub_distrib, hA, hval]
      _ = 0 := sub_self 1
  have hnn : ∀ x y a b, 0 ≤ G.μ x y * (if G.D x y a b then 0 else 1) * r x y a b :=
    fun x y a b => mul_nonneg (mul_nonneg (G.μ_nonneg x y) (by split_ifs <;> norm_num)) (hr x y a b)
  have hx := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hnn x y a b).mp hzero x
      (Finset.mem_univ _)
  have hy := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => hnn x y a b).mp hx y (Finset.mem_univ _)
  have ha := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    hnn x y a b).mp hy a (Finset.mem_univ _)
  have hb := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => hnn x y a b).mp ha b
    (Finset.mem_univ _)
  rw [hD] at hb
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hb
  exact (mul_eq_zero.mp hb).resolve_left hμ.ne'

theorem isSolution_of_trace {𝒜 : Type*} [CStarAlgebra 𝒜] (S : MIPRE.CommutingStrategy G)
    (hS : S.value = 1) (Ψ : FreeStarAlgebra (Fin n × Fin k) →⋆ₐ[ℂ] S.alg)
    (hΨ : ∀ w, Ψ (gen w) = S.P.M w.1 w.2) (π : FreeStarAlgebra (Fin n × Fin k) →⋆ₐ[ℂ] 𝒜)
    (τ : 𝒜 →ₗ[ℂ] ℂ) (hτ : ∀ z, τ (π z) = S.τ (Ψ z)) (hf : ∀ T, τ (star T * T) = 0 → T = 0)
    (hker : ∀ z, Ψ z = 0 → π z = 0) :
    IsSolution (gameSystem G) (gameAssignment fun x a => π (gen (x, a))) := by
  classical
  have hRproj : ∀ x a, IsStarProjection (π (gen (x, a))) := fun x a => by
    refine ⟨?_, ?_⟩
    · show π (gen (x, a)) * π (gen (x, a)) = π (gen (x, a))
      rw [← map_mul, ← sub_eq_zero, ← map_sub]
      refine hker _ ?_
      rw [map_sub, map_mul, hΨ, S.P.projective, sub_self]
    · show star (π (gen (x, a))) = π (gen (x, a))
      rw [← map_star]
      congr 1
      rw [gen, star_word, List.reverse_singleton]
  have hRsum : ∀ x, ∑ a, π (gen (x, a)) = 1 := fun x => by
    have h0 := hker (∑ a, gen (x, a) - 1) (by
      rw [map_sub, map_sum, map_one]
      simp_rw [hΨ]
      rw [S.P.normalized, sub_self])
    rwa [map_sub, map_sum, map_one, sub_eq_zero] at h0
  have hRsa : ∀ x a, star (π (gen (x, a))) = π (gen (x, a)) := fun x a =>
    (hRproj x a).isSelfAdjoint.star_eq
  refine isSolution_gameSystem hRproj hRsum fun x y a b hμ hD => ?_
  have hz := re_trace_eq_zero_of_value_eq_one S hS hμ hD
  have hnn : 0 ≤ S.τ (S.P.M x a * S.P.M y b) := S.τ.nonneg_mul (S.P.selfAdjoint x a)
    (S.P.projective x a) (S.P.selfAdjoint y b) (S.P.projective y b)
  have hz0 : S.τ (S.P.M x a * S.P.M y b) = 0 := by
    refine Complex.ext hz ?_
    simpa using (Complex.le_def.mp hnn).2.symm
  have hT : π (gen (y, b)) * π (gen (x, a)) = 0 := by
    apply hf
    rw [star_mul, hRsa, hRsa, mul_assoc, ← mul_assoc (π (gen (y, b))),
      (hRproj y b).isIdempotentElem.eq, ← mul_assoc, ← map_mul, ← map_mul, hτ, map_mul Ψ, map_mul Ψ,
      hΨ, hΨ, S.τ.map_mul_comm, ← mul_assoc, S.P.projective, hz0]
  rw [← hRsa x a, ← hRsa y b, ← star_mul, hT, star_zero]

theorem solvableIn_faithfulTraceModel_of_value_eq_one (S : MIPRE.CommutingStrategy G)
    (hS : S.value = 1) : SolvableIn faithfulTraceModel.{u} (gameSystem G) := by
  classical
  have hMsa : ∀ w : Fin n × Fin k, star (S.P.M w.1 w.2) = S.P.M w.1 w.2 := fun w =>
    S.P.selfAdjoint _ _
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : FreeStarAlgebra (Fin n × Fin k) →⋆ₐ[ℂ] S.alg,
      ∀ w, Ψ (gen w) = S.P.M w.1 w.2 := ⟨lift _ hMsa, lift_gen _ hMsa⟩
  let φ : FreeStarAlgebra (Fin n × Fin k) →ₗ[ℂ] ℂ := S.τ.toLinearMap ∘ₗ Ψ.toLinearMap
  let ρs : Set (FreeStarAlgebra (Fin n × Fin k)) := {ρ | Ψ ρ = 0}
  have hφapp : ∀ z, φ z = S.τ (Ψ z) := fun z => rfl
  have hstar : ∀ z, φ (star z) = star (φ z) := fun z => by
    rw [hφapp, hφapp, map_star, MIPRE.TracialState.map_star, Complex.star_def]
  have hidem : ∀ w, gen w * gen w - gen w ∈ ρs := fun w => by
    show Ψ _ = 0
    rw [map_sub, map_mul, hΨ, S.P.projective, sub_self]
  have hφ : ∀ c ∈ quadraticModule ⊤ ρs true, 0 ≤ φ c := by
    rintro x ⟨l, hl, rfl⟩
    rw [map_list_sum, List.map_map]
    refine List.sum_nonneg fun z hz => ?_
    obtain ⟨⟨t, y⟩, hq, rfl⟩ := List.mem_map.mp hz
    obtain ⟨-, hq0, hgen⟩ := hl _ hq
    simp only [Function.comp_apply, map_smul, smul_eq_mul]
    refine mul_nonneg (Complex.zero_le_real.mpr hq0) ?_
    rw [hφapp]
    rcases hgen with ⟨b, rfl⟩ | ⟨u, s, s', ρ, hρ, rfl⟩ | ⟨-, u, s, s', rfl⟩
    · rw [map_mul, map_star]
      exact S.τ.star_mul_self_nonneg _
    · have hρ' : Ψ ρ = 0 := hρ
      rw [map_add, map_star, map_smul, map_mul, map_mul, hρ']
      simp
    · have hX : S.τ (Ψ (Complex.I ^ u • (word s * word s' - word s' * word s))) = 0 := by
        rw [map_smul, map_sub, map_mul, map_mul, map_smul, map_sub, S.τ.map_mul_comm, sub_self,
          smul_zero]
      refine le_of_eq (Eq.symm ?_)
      rw [map_add, map_star, map_add, MIPRE.TracialState.map_star, hX, map_zero, add_zero]
  have hφ1 : φ 1 = 1 := by rw [hφapp, map_one, S.τ.map_one]
  exact ⟨State.traceAlg.{u} φ hφ hstar hidem, inferInstance,
    State.faithfulTraceModel_traceAlg φ hφ hstar hidem hφ1, _,
    isSolution_of_trace S hS Ψ hΨ (State.traceRep.{u} φ hφ hstar hidem)
      (State.vectorTrace φ hφ hstar hidem) (fun z => State.vectorTrace_traceRep φ hφ hstar hidem z)
      (State.eq_zero_of_vectorTrace φ hφ hstar hidem)
      fun z hz => Subtype.ext (State.rep_eq_zero.{u} φ hφ hstar hidem (ρ := z) hz)⟩

end B0127
