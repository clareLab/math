module

public import B0156.Elementary.BelowThreshold
public import B0156.Elementary.SiteVector

@[expose] public section

namespace B0156

open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker

variable {n : ℕ}

def lowerHalf (n : ℕ) : Finset (Fin n) := univ.filter fun i => (i : ℕ) < n / 2

def upperHalf (n : ℕ) : Finset (Fin n) := univ.filter fun i => ¬ ((i : ℕ) < n / 2)

lemma card_lowerHalf : (lowerHalf n).card = n / 2 := by
  rw [lowerHalf, Fin.card_filter_val_lt]
  omega

lemma card_upperHalf : (upperHalf n).card = (n + 1) / 2 := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i : Fin n => (i : ℕ) < n / 2)
  rw [card_univ, Fintype.card_fin] at h
  change (lowerHalf n).card + (upperHalf n).card = n at h
  rw [card_lowerHalf] at h
  omega

lemma mem_lowerHalf {i : Fin n} : i ∈ lowerHalf n ↔ (i : ℕ) < n / 2 := by
  simp [lowerHalf]

lemma mem_upperHalf {i : Fin n} : i ∈ upperHalf n ↔ ¬ ((i : ℕ) < n / 2) := by
  simp [upperHalf]

lemma two_level_count' {a b ε m s Z : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hε0 : 0 < ε)
    (hf : (1 + ε) * a ^ 2 < (1 - ε) * b ^ 2)
    (h1 : (1 - ε) * (a * s + b * (m - s)) ≤ a * Z)
    (h2 : b * Z ≤ (1 + ε) * (b * s + a * (m - s))) :
    ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2) /
        ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b) * m ≤ s := by
  have hd : 0 < (1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b := by
    nlinarith [mul_nonneg (mul_nonneg hε0.le ha) hb.le]
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  nlinarith [mul_le_mul_of_nonneg_left h1 hb.le, mul_le_mul_of_nonneg_left h2 ha]

lemma star_lower_bound {M : TwoQubitMatrix} {L R : Finset (Fin n)}
    (g : Fin n × Fin n → Fin n × Fin n) (hg : Function.Injective g) {a b ε : ℝ} (ha : 0 ≤ a)
    (hb : 0 < b) (hε0 : 0 < ε) (hT : (1 + ε) * a ^ 2 < (1 - ε) * b ^ 2)
    (htest : ∀ i ∈ L, ∀ S : Finset (Fin n), ∃ ψ : Config n → ℂ, ∃ c : ℝ, 0 < c ∧
      ∀ k ∈ L, ∀ j ∈ R, expectation (localTerm M (g (k, j)).1 (g (k, j)).2) ψ =
        if k = i then c * (if j ∈ S then a else b) else 0)
    (w : Fin n × Fin n → ℝ) (hw : IsSparsifier M ((L ×ˢ R).image g) 1 w ε) :
    ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2) /
        ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b) * ((L.card : ℝ) * R.card) ≤
      (supportCard ((L ×ˢ R).image g) w : ℝ) := by
  set x₀ := ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2) /
    ((1 - ε) * b ^ 2 - (1 + ε) * a ^ 2 + 2 * ε * a * b)
  have hexp : ∀ (v : Fin n × Fin n → ℝ) (ψ : Config n → ℂ),
      expectation (hamiltonian M ((L ×ˢ R).image g) v) ψ =
        ∑ k ∈ L, ∑ j ∈ R, v (g (k, j)) *
          expectation (localTerm M (g (k, j)).1 (g (k, j)).2) ψ := by
    intro v ψ
    rw [expectation_hamiltonian, sum_image (fun x _ y _ h => hg h), sum_product]
  have hcard : (supportCard ((L ×ˢ R).image g) w : ℝ) =
      ∑ i ∈ L, ((R.filter fun j => w (g (i, j)) ≠ 0).card : ℝ) := by
    unfold supportCard
    rw [filter_image, card_image_of_injective _ hg, card_filter, sum_product]
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [card_filter]
    push_cast
    rfl
  have hstar : ∀ i ∈ L, x₀ * R.card ≤ ((R.filter fun j => w (g (i, j)) ≠ 0).card : ℝ) := by
    intro i hi
    set S := R.filter fun j => w (g (i, j)) ≠ 0 with hS
    have hval : ∀ (S' : Finset (Fin n)) (v : Fin n × Fin n → ℝ) (ψ : Config n → ℂ) (c : ℝ),
        (∀ k ∈ L, ∀ j ∈ R, expectation (localTerm M (g (k, j)).1 (g (k, j)).2) ψ =
          if k = i then c * (if j ∈ S' then a else b) else 0) →
        expectation (hamiltonian M ((L ×ˢ R).image g) v) ψ =
          c * ∑ j ∈ R, v (g (i, j)) * (if j ∈ S' then a else b) := by
      intro S' v ψ c hψ
      rw [hexp, sum_eq_single i, mul_sum]
      · refine sum_congr rfl fun j hj => ?_
        rw [hψ i hi j hj, ite_eq_left rfl]
        ring
      · intro k hk hki
        refine sum_eq_zero fun j hj => ?_
        rw [hψ k hk j hj, ite_eq_right hki, mul_zero]
      · intro h
        exact absurd hi h
    obtain ⟨ψ₁, c₁, hc₁, h₁⟩ := htest i hi S
    obtain ⟨ψ₂, c₂, hc₂, h₂⟩ := htest i hi (R \ S)
    have low := expectation_mono hw.2.2.1 ψ₁
    have upp := expectation_mono hw.2.2.2 ψ₂
    rw [expectation_smul, hval S _ ψ₁ c₁ h₁, hval S _ ψ₁ c₁ h₁] at low
    rw [expectation_smul, hval (R \ S) _ ψ₂ c₂ h₂, hval (R \ S) _ ψ₂ c₂ h₂] at upp
    simp only [Pi.one_apply, one_mul] at low upp
    have low' : (1 - ε) * ∑ j ∈ R, (if j ∈ S then a else b) ≤
        ∑ j ∈ R, w (g (i, j)) * (if j ∈ S then a else b) := by
      have : ((1 - ε) * ∑ j ∈ R, (if j ∈ S then a else b)) * c₁ ≤
          (∑ j ∈ R, w (g (i, j)) * (if j ∈ S then a else b)) * c₁ := by linarith
      exact le_of_mul_le_mul_right this hc₁
    have upp' : ∑ j ∈ R, w (g (i, j)) * (if j ∈ R \ S then a else b) ≤
        (1 + ε) * ∑ j ∈ R, (if j ∈ R \ S then a else b) := by
      have : (∑ j ∈ R, w (g (i, j)) * (if j ∈ R \ S then a else b)) * c₂ ≤
          ((1 + ε) * ∑ j ∈ R, (if j ∈ R \ S then a else b)) * c₂ := by linarith
      exact le_of_mul_le_mul_right this hc₂
    have sw : ∀ j ∈ R, (if j ∈ R \ S then a else b) = (if j ∈ S then b else a) := by
      intro j hj
      by_cases h : j ∈ S
      · rw [ite_eq_right (fun h' => (mem_sdiff.mp h').2 h), ite_eq_left h]
      · rw [ite_eq_left (mem_sdiff.mpr ⟨hj, h⟩), ite_eq_right h]
    have hPS : ∀ j ∈ R, (j ∈ S ↔ w (g (i, j)) ≠ 0) := fun j hj => by
      rw [hS, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hj, h⟩⟩
    have e1 : ∑ j ∈ R, w (g (i, j)) * (if j ∈ R \ S then a else b) =
        b * ∑ j ∈ R, w (g (i, j)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [sw j hj]
      by_cases h : j ∈ S
      · rw [ite_eq_left h]
        ring
      · have : w (g (i, j)) = 0 := by
          by_contra h'
          exact h ((hPS j hj).mpr h')
        rw [this]
        ring
    have e2 : ∑ j ∈ R, (if j ∈ R \ S then a else b) =
        ∑ j ∈ R, (if w (g (i, j)) ≠ 0 then b else a) :=
      sum_congr rfl fun j hj => by rw [sw j hj]; exact if_congr (hPS j hj) rfl rfl
    have e3 : ∑ j ∈ R, w (g (i, j)) * (if j ∈ S then a else b) =
        a * ∑ j ∈ R, w (g (i, j)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      by_cases h : j ∈ S
      · rw [ite_eq_left h]
        ring
      · have : w (g (i, j)) = 0 := by
          by_contra h'
          exact h ((hPS j hj).mpr h')
        rw [this]
        ring
    have e4 : ∑ j ∈ R, (if j ∈ S then a else b) =
        ∑ j ∈ R, (if w (g (i, j)) ≠ 0 then a else b) :=
      sum_congr rfl fun j hj => if_congr (hPS j hj) rfl rfl
    rw [e3, e4, sum_ite_finset] at low'
    rw [e1, e2, sum_ite_finset] at upp'
    exact two_level_count' ha hb hε0 hT low' upp'
  rw [hcard]
  calc x₀ * ((L.card : ℝ) * R.card) = ∑ i ∈ L, x₀ * R.card := by
        rw [sum_const, nsmul_eq_mul]
        ring
    _ ≤ _ := sum_le_sum hstar

lemma kronVector_smul (c d : ℂ) (x y : Fin 2 → ℂ) :
    kronVector (c • x) (d • y) = (c * d) • kronVector x y := by
  ext z
  simp only [kronVector, Pi.smul_apply, smul_eq_mul]
  ring

lemma kronVector_zero_left (y : Fin 2 → ℂ) : kronVector 0 y = 0 := by
  ext z
  simp [kronVector]

lemma kronVector_zero_right (x : Fin 2 → ℂ) : kronVector x 0 = 0 := by
  ext z
  simp [kronVector]

def testFamily (p f f' : Fin 2 → ℂ) (i : Fin n) (S : Finset (Fin n)) : Fin n → Fin 2 → ℂ :=
  fun k => if k = i then p else if (k : ℕ) < n / 2 then perpVector p else if k ∈ S then f else f'

lemma testFamily_ne_zero {p f f' : Fin 2 → ℂ} (hp : p ≠ 0) (hf : f ≠ 0) (hf' : f' ≠ 0)
    (i : Fin n) (S : Finset (Fin n)) (k : Fin n) : testFamily p f f' i S k ≠ 0 := by
  simp only [testFamily]
  split_ifs
  exacts [hp, perpVector_ne_zero hp, hf, hf']

lemma testFamily_self (p f f' : Fin 2 → ℂ) (i : Fin n) (S : Finset (Fin n)) :
    testFamily p f f' i S i = p := by
  simp [testFamily]

lemma testFamily_lower (p f f' : Fin 2 → ℂ) {i k : Fin n} (S : Finset (Fin n)) (hki : k ≠ i)
    (hk : k ∈ lowerHalf n) : testFamily p f f' i S k = perpVector p := by
  simp [testFamily, hki, mem_lowerHalf.mp hk]

lemma testFamily_upper (p f f' : Fin 2 → ℂ) {i j : Fin n} (S : Finset (Fin n))
    (hi : i ∈ lowerHalf n) (hj : j ∈ upperHalf n) :
    testFamily p f f' i S j = if j ∈ S then f else f' := by
  have h1 := mem_upperHalf.mp hj
  have h2 : j ≠ i := fun h => h1 (h ▸ mem_lowerHalf.mp hi)
  simp [testFamily, h1, h2]

lemma ne_of_lower_upper {k j : Fin n} (hk : k ∈ lowerHalf n) (hj : j ∈ upperHalf n) : k ≠ j :=
  fun h => mem_upperHalf.mp hj (h ▸ mem_lowerHalf.mp hk)

theorem productBelowThreshold : ProductBelowThreshold := by
  intro p B a b ε hp hB hB0 hab hε0 hε1 hT n hn M hM
  obtain ⟨ha1, -, ⟨fa, hfa, hBa⟩, ⟨fb, hfb, hBb⟩⟩ := hab
  have ha : 0 ≤ a := nonneg_of_posSemidef_of_eigen hB hfa hBa
  have hab' : a ≤ b := le_of_smul_one_le_of_eigen ha1 hfb hBb
  have hb : 0 < b := by
    by_contra hb'
    push Not at hb'
    nlinarith
  have hpp : 0 < (star p ⬝ᵥ p).re := re_dotProduct_star_self_pos hp
  set q : ℝ := (star p ⬝ᵥ p).re with hq
  have hPp : vecMulVec p (star p) *ᵥ p = (q : ℂ) • p := vecMulVec_mulVec_self p
  have hPperp : vecMulVec p (star p) *ᵥ perpVector p = 0 := vecMulVec_mulVec_perpVector p
  have hBS : ∀ (S : Finset (Fin n)) (j : Fin n), B *ᵥ (if j ∈ S then fa else fb) =
      ((if j ∈ S then a else b : ℝ) : ℂ) • (if j ∈ S then fa else fb) := by
    intro S j
    split_ifs
    exacts [hBa, hBb]
  have hφ := fun i S => testFamily_ne_zero (n := n) hp hfa hfb i S
  have hE : ∀ i S, 0 < q * expectation 1 (siteVector (testFamily p fa fb i S)) :=
    fun i S => mul_pos hpp (expectation_one_pos (siteVector_ne_zero _ (hφ i S)))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hM
  rcases hM with rfl | rfl
  · refine ⟨(lowerHalf n ×ˢ upperHalf n).image id, ?_, fun w hw => ?_⟩
    · intro T hT
      obtain ⟨⟨k, j⟩, hkj, rfl⟩ := mem_image.mp hT
      obtain ⟨hk, hj⟩ := mem_product.mp hkj
      exact ne_of_lower_upper hk hj
    have h := star_lower_bound id Function.injective_id ha hb hε0 hT ?_ w hw
    · rw [card_lowerHalf, card_upperHalf] at h
      exact h
    intro i hi S
    refine ⟨siteVector (testFamily p fa fb i S), _, hE i S, fun k hk j hj => ?_⟩
    have hkj := ne_of_lower_upper hk hj
    show expectation (localTerm _ k j) _ = _
    rw [expectation_siteVector_eigen _ _ (hφ i S) hkj
      (μ := if k = i then q * (if j ∈ S then a else b) else 0)]
    · split_ifs <;> ring
    · rw [kronecker_mulVec_kronVector, testFamily_upper p fa fb S hi hj, hBS]
      by_cases hki : k = i
      · rw [hki, testFamily_self, hPp, kronVector_smul, ite_eq_left rfl, Complex.ofReal_mul]
      · rw [testFamily_lower p fa fb S hki hk, hPperp, kronVector_zero_left, ite_eq_right hki,
          Complex.ofReal_zero, zero_smul]
  · refine ⟨(lowerHalf n ×ˢ upperHalf n).image Prod.swap, ?_, fun w hw => ?_⟩
    · intro T hT
      obtain ⟨⟨k, j⟩, hkj, rfl⟩ := mem_image.mp hT
      obtain ⟨hk, hj⟩ := mem_product.mp hkj
      exact (ne_of_lower_upper hk hj).symm
    have h := star_lower_bound Prod.swap Prod.swap_injective ha hb hε0 hT ?_ w hw
    · rw [card_lowerHalf, card_upperHalf] at h
      exact h
    intro i hi S
    refine ⟨siteVector (testFamily p fa fb i S), _, hE i S, fun k hk j hj => ?_⟩
    have hjk := (ne_of_lower_upper hk hj).symm
    show expectation (localTerm _ j k) _ = _
    rw [expectation_siteVector_eigen _ _ (hφ i S) hjk
      (μ := if k = i then q * (if j ∈ S then a else b) else 0)]
    · split_ifs <;> ring
    · rw [kronecker_mulVec_kronVector, testFamily_upper p fa fb S hi hj, hBS]
      by_cases hki : k = i
      · rw [hki, testFamily_self, hPp, kronVector_smul, ite_eq_left rfl, Complex.ofReal_mul,
          mul_comm (q : ℂ)]
      · rw [testFamily_lower p fa fb S hki hk, hPperp, kronVector_zero_right, ite_eq_right hki,
          Complex.ofReal_zero, zero_smul]

end B0156
