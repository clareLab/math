module

public import B0156.Basic.Loewner

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

variable {n : ℕ}

lemma expectation_hamiltonian_witness {M : TwoQubitMatrix} {H : Finset (Fin n × Fin n)}
    {w : Fin n × Fin n → ℝ} {ε : ℝ} (hw : IsSparsifier M H 1 w ε) (hε : ε < 1)
    {T : Fin n × Fin n} (hT : T ∈ H) {ψ : Config n → ℂ}
    (h0 : ∀ T' ∈ H, T' ≠ T → expectation (localTerm M T'.1 T'.2) ψ = 0)
    (hpos : 0 < expectation (localTerm M T.1 T.2) ψ) : w T ≠ 0 := by
  have h := expectation_mono hw.2.2.1 ψ
  rw [expectation_smul, expectation_hamiltonian, expectation_hamiltonian, sum_eq_single T,
    sum_eq_single T] at h
  · intro hwT
    rw [hwT, Pi.one_apply] at h
    nlinarith
  · intro T' hT' hne
    rw [h0 T' hT' hne, mul_zero]
  · intro h'
    exact absurd hT h'
  · intro T' hT' hne
    rw [h0 T' hT' hne, mul_zero]
  · intro h'
    exact absurd hT h'

def pairFirst (k : Fin (n / 2)) : Fin n := ⟨2 * k.1, by have := k.2; omega⟩

def pairSecond (k : Fin (n / 2)) : Fin n := ⟨2 * k.1 + 1, by have := k.2; omega⟩

lemma pairFirst_injective : Function.Injective (pairFirst (n := n)) := by
  intro k k' h
  have := congrArg Fin.val h
  simp only [pairFirst] at this
  exact Fin.ext (by omega)

lemma pairSecond_injective : Function.Injective (pairSecond (n := n)) := by
  intro k k' h
  have := congrArg Fin.val h
  simp only [pairSecond] at this
  exact Fin.ext (by omega)

lemma pairFirst_ne_pairSecond (k k' : Fin (n / 2)) : pairFirst k ≠ pairSecond k' := by
  intro h
  have := congrArg Fin.val h
  simp only [pairFirst, pairSecond] at this
  omega

def pairSet (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.image fun k : Fin (n / 2) => (pairFirst k, pairSecond k)

lemma pair_injective :
    Function.Injective fun k : Fin (n / 2) => (pairFirst k, pairSecond k) :=
  fun _ _ h => pairFirst_injective (congrArg Prod.fst h)

lemma distinctPairs_pairSet : DistinctPairs (pairSet n) := by
  intro T hT
  obtain ⟨k, -, rfl⟩ := mem_image.mp hT
  exact pairFirst_ne_pairSecond k k

lemma card_pairSet : (pairSet n).card = n / 2 := by
  rw [pairSet, card_image_of_injective _ pair_injective, card_univ, Fintype.card_fin]

def pairVector (χ : Fin (n / 2) → Fin 2 × Fin 2 → ℂ) : Config n → ℂ :=
  fun U => ∏ k, χ k (bit U (pairFirst k), bit U (pairSecond k))

lemma bit_sdiff_pair {U : Config n} {p i j : Fin n} (hi : p ≠ i) (hj : p ≠ j) :
    bit (U \ {i, j}) p = bit U p := by
  unfold bit
  simp [hi, hj]

lemma pairVector_eq_productVector (χ : Fin (n / 2) → Fin 2 × Fin 2 → ℂ) (k₀ : Fin (n / 2)) :
    pairVector χ = productVector (i := pairFirst k₀) (j := pairSecond k₀) (χ k₀)
      (fun R => ∏ k ∈ univ.erase k₀, χ k (bit R (pairFirst k), bit R (pairSecond k))) := by
  funext U
  simp only [pairVector, productVector]
  rw [← mul_prod_erase univ _ (mem_univ k₀)]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  have hk' : k ≠ k₀ := ne_of_mem_erase hk
  rw [bit_sdiff_pair (fun h => hk' (pairFirst_injective h)) (pairFirst_ne_pairSecond k k₀),
    bit_sdiff_pair (fun h => pairFirst_ne_pairSecond k₀ k h.symm)
      (fun h => hk' (pairSecond_injective h))]

lemma pairVector_ne_zero (χ : Fin (n / 2) → Fin 2 × Fin 2 → ℂ) (hχ : ∀ k, χ k ≠ 0) :
    pairVector χ ≠ 0 := by
  classical
  have hx : ∀ k, ∃ x, χ k x ≠ 0 := fun k => by
    by_contra h
    push Not at h
    exact hχ k (funext h)
  choose x hx using hx
  let U : Config n := univ.filter fun p =>
    ∃ k, (p = pairFirst k ∧ (x k).1 = 1) ∨ (p = pairSecond k ∧ (x k).2 = 1)
  have m1 : ∀ k, pairFirst k ∈ U ↔ (x k).1 = 1 := by
    intro k
    simp only [U, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨k', (⟨he, h⟩ | ⟨he, h⟩)⟩
      · rw [pairFirst_injective he]
        exact h
      · exact absurd he (pairFirst_ne_pairSecond k k')
    · intro h
      exact ⟨k, Or.inl ⟨rfl, h⟩⟩
  have m2 : ∀ k, pairSecond k ∈ U ↔ (x k).2 = 1 := by
    intro k
    simp only [U, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨k', (⟨he, h⟩ | ⟨he, h⟩)⟩
      · exact absurd he.symm (pairFirst_ne_pairSecond k' k)
      · rw [pairSecond_injective he]
        exact h
    · intro h
      exact ⟨k, Or.inr ⟨rfl, h⟩⟩
  have h1 : ∀ k, bit U (pairFirst k) = (x k).1 := by
    intro k
    unfold bit
    simp only [m1 k]
    exact fin_two_ite _
  have h2 : ∀ k, bit U (pairSecond k) = (x k).2 := by
    intro k
    unfold bit
    simp only [m2 k]
    exact fin_two_ite _
  intro h
  have hU := congrFun h U
  simp only [pairVector, h1, h2, Pi.zero_apply] at hU
  exact prod_ne_zero_iff.mpr (fun k _ => by simpa using hx k) hU

lemma re_dotProduct_eigen {X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} {v : Fin 2 × Fin 2 → ℂ}
    {σ : ℝ} (h : X *ᵥ v = (σ : ℂ) • v) : (star v ⬝ᵥ (X *ᵥ v)).re = σ * (star v ⬝ᵥ v).re := by
  rw [h, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma expectation_pairVector (M : TwoQubitMatrix) (χ : Fin (n / 2) → Fin 2 × Fin 2 → ℂ)
    (k : Fin (n / 2)) :
    expectation (localTerm M (pairFirst k) (pairSecond k)) (pairVector χ) *
        (star (χ k) ⬝ᵥ χ k).re =
      (star (χ k) ⬝ᵥ (M *ᵥ χ k)).re * expectation 1 (pairVector χ) := by
  rw [pairVector_eq_productVector χ k]
  exact expectation_productVector M (pairFirst_ne_pairSecond k k) _ _

lemma expectation_one_pos {ψ : Config n → ℂ} (hψ : ψ ≠ 0) : 0 < expectation 1 ψ := by
  unfold expectation
  rw [one_mulVec]
  exact re_dotProduct_star_self_pos hψ

lemma supportCard_pairSet_eq (w : Fin n × Fin n → ℝ) :
    supportCard (pairSet n) w =
      (univ.filter fun k : Fin (n / 2) => w (pairFirst k, pairSecond k) ≠ 0).card := by
  unfold supportCard pairSet
  rw [filter_image, card_image_of_injective _ pair_injective]

lemma singular_lower_bound {M : TwoQubitMatrix} (hM : M.PosSemidef) (hM0 : M ≠ 0)
    {u : Fin 2 × Fin 2 → ℂ} (hu : u ≠ 0) (hMu : M *ᵥ u = 0) {ε : ℝ} (hε : ε < 1) :
    ∃ H : Finset (Fin n × Fin n), DistinctPairs H ∧
      ∀ w, IsSparsifier M H 1 w ε → n / 2 ≤ supportCard H w := by
  have hv : ∃ v, M *ᵥ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hM0 (Matrix.ext_of_mulVec_single fun i => by rw [h, zero_mulVec])
  obtain ⟨v, hv⟩ := hv
  have hv0 : v ≠ 0 := fun h => hv (by rw [h, mulVec_zero])
  have hvpos : 0 < (star v ⬝ᵥ (M *ᵥ v)).re := by
    have h1 := hM.dotProduct_mulVec_nonneg v
    have h2 : star v ⬝ᵥ (M *ᵥ v) ≠ 0 := fun h => hv (hM.dotProduct_mulVec_zero_iff.mp h)
    have h3 := Complex.le_def.mp h1
    simp only [Complex.zero_re, Complex.zero_im] at h3
    rcases h3.1.lt_or_eq with h4 | h4
    · exact h4
    · exact absurd (Complex.ext h4.symm h3.2.symm) h2
  refine ⟨pairSet n, distinctPairs_pairSet, fun w hw => ?_⟩
  rw [supportCard_pairSet_eq]
  have hall : ∀ k₀ : Fin (n / 2), w (pairFirst k₀, pairSecond k₀) ≠ 0 := by
    intro k₀
    let χ : Fin (n / 2) → Fin 2 × Fin 2 → ℂ := fun k => if k = k₀ then v else u
    have hχ : ∀ k, χ k ≠ 0 := fun k => by
      simp only [χ]
      split_ifs
      exacts [hv0, hu]
    have hψ := expectation_one_pos (pairVector_ne_zero χ hχ)
    refine expectation_hamiltonian_witness hw hε (mem_image_of_mem _ (mem_univ k₀))
      (ψ := pairVector χ) ?_ ?_
    · intro T' hT' hne
      obtain ⟨k, -, rfl⟩ := mem_image.mp hT'
      have hk : k ≠ k₀ := fun h => hne (by rw [h])
      have e := expectation_pairVector M χ k
      simp only [χ, ite_eq_right hk, hMu, dotProduct_zero, Complex.zero_re, zero_mul] at e
      have := re_dotProduct_star_self_pos hu
      exact (mul_eq_zero.mp e).resolve_right this.ne'
    · have e := expectation_pairVector M χ k₀
      simp only [χ, ite_eq_left rfl] at e
      have := re_dotProduct_star_self_pos hv0
      by_contra hle
      push Not at hle
      nlinarith [mul_pos hvpos hψ]
  have : (univ.filter fun k : Fin (n / 2) => w (pairFirst k, pairSecond k) ≠ 0) = univ :=
    filter_true_of_mem fun k _ => hall k
  rw [this, card_univ, Fintype.card_fin]

end B0156
