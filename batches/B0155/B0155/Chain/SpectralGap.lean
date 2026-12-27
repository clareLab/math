module

public import B0155.Chain.Spectral
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

namespace B0155

open Matrix Finset

noncomputable section

variable {n : ℕ} {w : Matrix (Fin n) (Fin n) ℝ} (hw : IsEdgeRates w)

include hw

theorem sum_walkEigenvector_mul_walkEigenvector (j j' : Fin n) :
    ∑ a, walkEigenvector hw j a * walkEigenvector hw j' a = if j = j' then 1 else 0 := by
  have hU := mem_unitaryGroup_iff'.1 (generator_isHermitian hw).eigenvectorUnitary.2
  have h := congrFun (congrFun hU j) j'
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [Matrix.star_apply, IsHermitian.eigenvectorUnitary_apply, walkEigenvector] using h

theorem walkEigenvector_expansion (f : Fin n → ℝ) (a : Fin n) :
    f a = ∑ j, (∑ b, walkEigenvector hw j b * f b) * walkEigenvector hw j a := by
  have h : ∀ b, ∑ j, walkEigenvector hw j b * f b * walkEigenvector hw j a =
      f b * if b = a then 1 else 0 := by
    intro b
    rw [← sum_walkEigenvector_mul hw b a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  calc f a = ∑ b, f b * if b = a then 1 else 0 := by simp
    _ = ∑ b, ∑ j, walkEigenvector hw j b * f b * walkEigenvector hw j a := by simp only [h]
    _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]

theorem generator_mulVec_expansion (f : Fin n → ℝ) (a : Fin n) :
    (generator w *ᵥ f) a = ∑ j, (∑ b, walkEigenvector hw j b * f b) * walkEigenvalue hw j *
      walkEigenvector hw j a := by
  have hf : f = ∑ j, (∑ b, walkEigenvector hw j b * f b) • walkEigenvector hw j := by
    funext c
    rw [walkEigenvector_expansion hw f c, Finset.sum_apply]
    rfl
  conv_lhs => rw [hf]
  rw [Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, walkEigenvector_eigen hw j, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]
  ring

theorem sum_mul_generator_mulVec_eq (f : Fin n → ℝ) :
    ∑ a, f a * (generator w *ᵥ f) a =
      ∑ j, walkEigenvalue hw j * (∑ b, walkEigenvector hw j b * f b) ^ 2 := by
  simp only [generator_mulVec_expansion hw f, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem sum_sq_eq_sum_coefficient (f : Fin n → ℝ) :
    ∑ a, f a ^ 2 = ∑ j, (∑ b, walkEigenvector hw j b * f b) ^ 2 := by
  have h : ∀ a, f a ^ 2 = ∑ j, f a * ((∑ b, walkEigenvector hw j b * f b) *
      walkEigenvector hw j a) := by
    intro a
    rw [← Finset.mul_sum, ← walkEigenvector_expansion hw f a, sq]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem card_zero_walkEigenvalue_le_one (hc : IsConnectedEdgeRates w) :
    (univ.filter fun j => walkEigenvalue hw j = 0).card ≤ 1 := by
  refine Finset.card_le_one.2 fun j hj j' hj' => ?_
  by_contra hne
  have hj0 := (Finset.mem_filter.1 hj).2
  have hj0' := (Finset.mem_filter.1 hj').2
  have horth := sum_walkEigenvector_mul_walkEigenvector hw j j'
  rw [ite_eq_right hne] at horth
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exact j.elim0
    · exact h
  set a₀ : Fin n := ⟨0, hn⟩
  have e1 : ∀ a, walkEigenvector hw j a = walkEigenvector hw j a₀ := fun a =>
    walkEigenvector_const hw hc hj0 a a₀
  have e2 : ∀ a, walkEigenvector hw j' a = walkEigenvector hw j' a₀ := fun a =>
    walkEigenvector_const hw hc hj0' a a₀
  simp only [e1, e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at horth
  have hs := sum_sq_walkEigenvector hw j
  have hs' := sum_sq_walkEigenvector hw j'
  simp only [e1, e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs hs'
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rcases mul_eq_zero.1 horth with h | h
  · linarith
  · rcases mul_eq_zero.1 h with h | h
    · rw [h] at hs
      simp at hs
    · rw [h] at hs'
      simp at hs'

theorem sum_zero_coefficient_le (hc : IsConnectedEdgeRates w) (f : Fin n → ℝ) :
    ∑ j ∈ univ.filter (fun j => walkEigenvalue hw j = 0),
      (∑ b, walkEigenvector hw j b * f b) ^ 2 ≤ (∑ b, f b) ^ 2 / n := by
  have hterm : ∀ j ∈ univ.filter (fun j => walkEigenvalue hw j = 0),
      (∑ b, walkEigenvector hw j b * f b) ^ 2 = (∑ b, f b) ^ 2 / n := by
    intro j hj
    have hj0 := (Finset.mem_filter.1 hj).2
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        exact j.elim0
      · exact h
    set a₀ : Fin n := ⟨0, hn⟩
    have e1 : ∀ a, walkEigenvector hw j a = walkEigenvector hw j a₀ := fun a =>
      walkEigenvector_const hw hc hj0 a a₀
    have hs := sum_sq_walkEigenvector hw j
    simp only [e1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    simp only [e1, ← Finset.mul_sum]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    rw [mul_pow, eq_div_iff hnR.ne']
    nlinarith [hs]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have h1 := card_zero_walkEigenvalue_le_one hw hc
  have h2 : 0 ≤ (∑ b, f b) ^ 2 / n := by positivity
  have h3 : ((univ.filter fun j => walkEigenvalue hw j = 0).card : ℝ) ≤ 1 := by exact_mod_cast h1
  nlinarith

theorem exists_walkEigenvalue_ne_zero (hn : 2 ≤ n) (hc : IsConnectedEdgeRates w) :
    ∃ j, walkEigenvalue hw j ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := card_zero_walkEigenvalue_le_one hw hc
  rw [Finset.filter_true_of_mem fun j _ => h j, Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem mem_range_of_eigen {μ : ℝ} {f : Fin n → ℝ} (hf : f ≠ 0)
    (h : generator w *ᵥ f = μ • f) : ∃ j, walkEigenvalue hw j = μ := by
  by_contra hne
  push Not at hne
  apply hf
  funext a
  rw [walkEigenvector_expansion hw f a, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hs := sum_mulVec_mul_of_isSymm (generator_isSymm (isReversibleRates_of_isEdgeRates hw).1)
    (walkEigenvector hw j) f
  rw [walkEigenvector_eigen hw j, h] at hs
  simp only [Pi.smul_apply, smul_eq_mul] at hs
  have h2 : (walkEigenvalue hw j - μ) * ∑ b, walkEigenvector hw j b * f b = 0 := by
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
    rw [show ∑ i, walkEigenvalue hw j * (walkEigenvector hw j i * f i) =
      ∑ x, walkEigenvalue hw j * walkEigenvector hw j x * f x from
        Finset.sum_congr rfl fun i _ => by ring, hs]
    rw [sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by ring
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (sub_eq_zero.1 h3) (hne j)
  · rw [h3, zero_mul]

theorem spectralGap_mem (hn : 2 ≤ n) (hc : IsConnectedEdgeRates w) :
    spectralGap w ∈ {μ : ℝ | 0 < μ ∧ ∃ f : Fin n → ℝ, f ≠ 0 ∧ generator w *ᵥ f = μ • f} := by
  set E := {μ : ℝ | 0 < μ ∧ ∃ f : Fin n → ℝ, f ≠ 0 ∧ generator w *ᵥ f = μ • f}
  have hfin : E.Finite := by
    refine (Set.finite_range (walkEigenvalue hw)).subset fun μ hμ => ?_
    obtain ⟨f, hf, h⟩ := hμ.2
    exact mem_range_of_eigen hw hf h
  have hne : E.Nonempty := by
    obtain ⟨j, hj⟩ := exists_walkEigenvalue_ne_zero hw hn hc
    refine ⟨walkEigenvalue hw j, lt_of_le_of_ne (walkEigenvalue_nonneg hw j) (Ne.symm hj),
      walkEigenvector hw j, fun h0 => ?_, walkEigenvector_eigen hw j⟩
    have hs := sum_sq_walkEigenvector hw j
    rw [h0] at hs
    simp at hs
  exact hne.csInf_mem hfin

theorem spectralGap_pos (hn : 2 ≤ n) (hc : IsConnectedEdgeRates w) : 0 < spectralGap w :=
  (spectralGap_mem hw hn hc).1

theorem spectralGap_le_walkEigenvalue {j : Fin n} (hj : walkEigenvalue hw j ≠ 0) :
    spectralGap w ≤ walkEigenvalue hw j := by
  refine csInf_le ⟨0, fun μ hμ => hμ.1.le⟩ ⟨lt_of_le_of_ne (walkEigenvalue_nonneg hw j)
    (Ne.symm hj), walkEigenvector hw j, fun h0 => ?_, walkEigenvector_eigen hw j⟩
  have hs := sum_sq_walkEigenvector hw j
  rw [h0] at hs
  simp at hs

theorem spectralGap_mul_le (hn : 2 ≤ n) (hc : IsConnectedEdgeRates w) (f : Fin n → ℝ) :
    spectralGap w * (∑ a, f a ^ 2 - (∑ a, f a) ^ 2 / n) ≤ ∑ a, f a * (generator w *ᵥ f) a := by
  set c : Fin n → ℝ := fun j => ∑ b, walkEigenvector hw j b * f b
  have hγ := (spectralGap_pos hw hn hc).le
  rw [sum_mul_generator_mulVec_eq hw f, sum_sq_eq_sum_coefficient hw f]
  have hsplit := Finset.sum_filter_add_sum_filter_not univ (fun j => walkEigenvalue hw j = 0)
    fun j => c j ^ 2
  have hz := sum_zero_coefficient_le hw hc f
  have hpos : spectralGap w * ∑ j ∈ univ.filter (fun j => ¬ walkEigenvalue hw j = 0), c j ^ 2 ≤
      ∑ j, walkEigenvalue hw j * c j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not univ
      (fun j => walkEigenvalue hw j = 0) fun j => walkEigenvalue hw j * c j ^ 2]
    have h0 : ∑ j ∈ univ.filter (fun j => walkEigenvalue hw j = 0),
        walkEigenvalue hw j * c j ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [(Finset.mem_filter.1 hj).2, zero_mul]
    rw [h0, zero_add]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_right (spectralGap_le_walkEigenvalue hw (Finset.mem_filter.1 hj).2)
        (sq_nonneg _)
  have : ∑ j, c j ^ 2 - (∑ a, f a) ^ 2 / n ≤
      ∑ j ∈ univ.filter (fun j => ¬ walkEigenvalue hw j = 0), c j ^ 2 := by
    rw [← hsplit]
    linarith
  calc spectralGap w * (∑ j, c j ^ 2 - (∑ a, f a) ^ 2 / n)
      ≤ spectralGap w * ∑ j ∈ univ.filter (fun j => ¬ walkEigenvalue hw j = 0), c j ^ 2 :=
        mul_le_mul_of_nonneg_left this hγ
    _ ≤ _ := hpos

end

end B0155
