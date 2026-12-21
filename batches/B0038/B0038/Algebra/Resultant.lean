module

public import B0038.Linear.Eval
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing

@[expose] public section

namespace B0038

open Module Polynomial

universe u

noncomputable section

variable {k : Type u} [Field k]

section Nonvanishing

theorem resultant_ne_zero_of_irreducible (P F : k[X][X]) (hP : P.Monic)
    (hirr : Irreducible P) (hF : ¬ P ∣ F) : P.resultant F ≠ 0 := by
  classical
  set K := FractionRing k[X]
  set φ := algebraMap k[X] K
  have hφ : Function.Injective φ := IsFractionRing.injective k[X] K
  have hirrK : Irreducible (P.map φ) :=
    (hP.irreducible_iff_irreducible_map_fraction_map (K := K)).1 hirr
  have hndvd : ¬ P.map φ ∣ F.map φ := by
    intro h
    apply hF
    rw [← modByMonic_eq_zero_iff_dvd hP]
    have h1 : (F %ₘ P).map φ = 0 := by
      rw [map_modByMonic φ hP]
      exact (modByMonic_eq_zero_iff_dvd (hP.map φ)).2 h
    exact (Polynomial.map_eq_zero_iff hφ).1 h1
  have hcop : IsCoprime (P.map φ) (F.map φ) := (hirrK.coprime_iff_not_dvd).2 hndvd
  have hres : resultant (P.map φ) (F.map φ) ≠ 0 := by
    intro h0
    rw [resultant_eq_zero_iff] at h0
    exact h0.2 hcop
  intro h0
  apply hres
  rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ, resultant_map_map, h0,
    map_zero]

theorem not_dvd_of_natDegree_lt (P F : k[X][X]) (hP : P.Monic) (hF : F ≠ 0)
    (hlt : F.natDegree < P.natDegree) : ¬ P ∣ F := by
  rintro ⟨Q, rfl⟩
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact hF (mul_zero P)
  rw [hP.natDegree_mul' hQ] at hlt
  omega

end Nonvanishing

section Degree

theorem natDegree_det_le {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n k[X]) (e : ℕ)
    (hM : ∀ i j, (M i j).natDegree ≤ e) : M.det.natDegree ≤ Fintype.card n * e := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  have h1 : (((Equiv.Perm.sign σ : ℤ) : k[X])).natDegree = 0 := natDegree_intCast _
  rw [h1, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : n, e := Finset.sum_le_sum fun i _ => hM _ _
    _ = Fintype.card n * e := by simp

theorem natDegree_resultant_le (Q₁ Q₂ : k[X][X]) (e : ℕ)
    (h₁ : ∀ b, (Q₁.coeff b).natDegree ≤ e) (h₂ : ∀ b, (Q₂.coeff b).natDegree ≤ e) :
    (Q₁.resultant Q₂).natDegree ≤ (Q₁.natDegree + Q₂.natDegree) * e := by
  unfold resultant
  have h := natDegree_det_le (sylvester Q₁ Q₂ Q₁.natDegree Q₂.natDegree) e fun i j => by
    unfold sylvester
    rw [Matrix.of_apply]
    refine Fin.addCases (fun j₁ => ?_) (fun j₁ => ?_) j
    · rw [Fin.addCases_left]
      split_ifs
      · exact h₂ _
      · simp
    · rw [Fin.addCases_right]
      split_ifs
      · exact h₁ _
      · simp
  simpa using h

end Degree

section Operator

variable {V : Type*} [AddCommGroup V] [Module k V]

theorem ev2_mul_monomial [FiniteDimensional k V] (T U : Module.End k V) (Q : k[X][X]) (b : ℕ)
    (c : k[X]) :
    ev2 T U (Q * monomial b c) = aeval T c * ev2 T U Q * U ^ b := by
  have hQ := Q.as_sum_range' (Q.natDegree + 1) (Nat.lt_succ_self _)
  conv_lhs => rw [hQ]
  rw [Finset.sum_mul, ev2_sum, ev2_eq_sum T U (Nat.lt_succ_self Q.natDegree), Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun c' _ => ?_
  rw [monomial_mul_monomial, ev2_monomial, mul_comm (Q.coeff c') c, map_mul, pow_add]
  simp only [mul_assoc]

theorem ev2_mul_right_eq [FiniteDimensional k V] (T U : Module.End k V) (Q p : k[X][X]) {n : ℕ}
    (hp : p.degree < n) :
    ev2 T U (Q * p) = ∑ b ∈ Finset.range n, aeval T (p.coeff b) * ev2 T U Q * U ^ b := by
  by_cases hp0 : p = 0
  · subst hp0
    simp
  have hpn : p.natDegree < n := (natDegree_lt_iff_degree_lt hp0).2 hp
  conv_lhs => rw [p.as_sum_range' n hpn]
  rw [Finset.mul_sum, ev2_sum]
  exact Finset.sum_congr rfl fun b _ => ev2_mul_monomial T U Q b _

theorem finrank_ker_inf_le_resultant [FiniteDimensional k V] (T U : Module.End k V)
    (Q₁ Q₂ : k[X][X])
    (h : Q₁.natDegree ≠ 0 ∨ Q₂.natDegree ≠ 0) :
    finrank k ↥(LinearMap.ker (ev2 T U Q₁) ⊓ LinearMap.ker (ev2 T U Q₂)) ≤
      finrank k (LinearMap.ker (aeval T (Q₁.resultant Q₂))) +
      ∑ j ∈ Finset.range Q₁.natDegree, rk (comm (ev2 T U Q₂) (U ^ j)) +
      ∑ j ∈ Finset.range Q₂.natDegree, rk (comm (ev2 T U Q₁) (U ^ j)) := by
  obtain ⟨p, q, hp, hq, e⟩ := exists_mul_add_mul_eq_C_resultant Q₁ Q₂ le_rfl le_rfl h
  set R := aeval T (Q₁.resultant Q₂) with hRdef
  set E₁ := ∑ b ∈ Finset.range Q₂.natDegree, aeval T (p.coeff b) * comm (ev2 T U Q₁) (U ^ b)
    with hE₁
  set E₂ := ∑ b ∈ Finset.range Q₁.natDegree, aeval T (q.coeff b) * comm (ev2 T U Q₂) (U ^ b)
    with hE₂
  have hR : R = ∑ b ∈ Finset.range Q₂.natDegree, aeval T (p.coeff b) * ev2 T U Q₁ * U ^ b +
      ∑ b ∈ Finset.range Q₁.natDegree, aeval T (q.coeff b) * ev2 T U Q₂ * U ^ b := by
    rw [← ev2_mul_right_eq T U Q₁ p hp, ← ev2_mul_right_eq T U Q₂ q hq, ← ev2_add, e, ev2_C]
  have hΦ : R - (E₁ + E₂) =
      ∑ b ∈ Finset.range Q₂.natDegree, aeval T (p.coeff b) * (U ^ b * ev2 T U Q₁) +
        ∑ b ∈ Finset.range Q₁.natDegree, aeval T (q.coeff b) * (U ^ b * ev2 T U Q₂) := by
    rw [hR, hE₁, hE₂]
    simp only [comm, mul_sub, Finset.sum_sub_distrib, mul_assoc]
    abel
  have hK : LinearMap.ker (ev2 T U Q₁) ⊓ LinearMap.ker (ev2 T U Q₂) ≤
      LinearMap.ker (R - (E₁ + E₂)) := by
    intro z hz
    rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hz
    rw [LinearMap.mem_ker, hΦ]
    simp [hz.1, hz.2]
  have hE : rk (E₁ + E₂) ≤
      ∑ j ∈ Finset.range Q₁.natDegree, rk (comm (ev2 T U Q₂) (U ^ j)) +
        ∑ j ∈ Finset.range Q₂.natDegree, rk (comm (ev2 T U Q₁) (U ^ j)) := by
    rw [add_comm (∑ j ∈ Finset.range Q₁.natDegree, _)]
    refine (rk_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (rk_sum_le _ _).trans (Finset.sum_le_sum fun b _ => rk_mul_le_right _ _)
    · exact (rk_sum_le _ _).trans (Finset.sum_le_sum fun b _ => rk_mul_le_right _ _)
  have h1 := Submodule.finrank_mono hK
  have h2 := finrank_ker_le_add_rk_sub (R - (E₁ + E₂)) R
  rw [show R - (E₁ + E₂) - R = -(E₁ + E₂) by abel, rk_neg] at h2
  omega

end Operator

end

end B0038
