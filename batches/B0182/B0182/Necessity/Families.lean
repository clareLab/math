module

public import B0182.Necessity.Quotient

@[expose] public section

namespace B0182

open Finset B0057
open scoped BigOperators ComplexConjugate Classical

theorem not_strongInverse_of_surjective {p q e a b k : ℕ} [hp : Fact p.Prime] [NeZero q]
    (hq : q = p ^ e) (he : 1 ≤ e) (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : k + 1 ≤ p * a + b) (hba : k + 1 ≤ a + p * b) (A : AdmissibleFamily p q a b k)
    (m : ℕ) [NeZero m] {ι : Type} (G : ι → Type) [∀ i, AddCommGroup (G i)]
    [∀ i, Fintype (G i)]
    (hsurj : ∀ n, ∃ i, ∃ π : G i →+ (Fin n → ZMod q), Function.Surjective π) :
    ¬ B0182.Statements.StrongInverse m k G := by
  intro hSI
  obtain ⟨C, hC0, hC⟩ := exists_cubeCorrelationBound p k a b hk ha hb hab hba
  have hden : 0 < 2 + C * 2 ^ (k + 2) := by positivity
  set c : ℝ := 1 / (2 * (2 + C * 2 ^ (k + 2))) with hcdef
  have hc : 0 < c := by positivity
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hanti : Antitone fun j : ℕ => c / (2 * ((j : ℝ) + 1)) := by
    intro i j hij
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact div_le_div_of_nonneg_left hc.le (by positivity) (by linarith)
  obtain ⟨M, hM⟩ := hSI ((p : ℝ) ^ (-(3 / 2 : ℝ))) (Real.rpow_pos_of_pos hp0 _)
    (fun j => c / (2 * ((j : ℝ) + 1))) (fun j => div_pos hc (by positivity)) hanti
  set τ : ℝ := 1 / (2 * (1 + 2 * C) * (M + 1)) with hτdef
  have hτ : 0 < τ := by positivity
  set N : ℝ := (Fintype.card (Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p) : ℝ)
    with hN
  set r := M + (k + 1 + 1 + (k + 1 + 1)) with hr
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt (N ^ 2 * ((r : ℕ) * (p : ℝ) ^ r) / τ ^ 2 * 4) hp1
  obtain ⟨i, π, hπ⟩ := hsurj n₀
  obtain ⟨V, hV⟩ := A.family.exists_sum_abs_patternLaw_sub_le hq he M n₀ (s := k + 1) hτ
  obtain ⟨ξ, η', hcorr⟩ := exists_correlation V.1
  have hP₀ := A.isNonclassicalPoly_correlation V.2 ξ η'
  have hP₀G := hP₀.comp_add π 0
  simp only [add_zero] at hP₀G
  obtain ⟨f, hf⟩ : ∃ f : G i → ℂ, ∀ x, f x = (AddCircle.toCircle (phase p (V.1 (π x))) : ℂ) :=
    ⟨_, fun _ => rfl⟩
  have hcorrG := expect_comp_surjective π hπ (fun y => (AddCircle.toCircle (phase p (V.1 y)) : ℂ) *
    conj (AddCircle.toCircle (toCircle (p ^ 2) (V.1 y).2.2 + toCircle (p ^ 2) (ξ * (V.1 y).1) +
      toCircle p (η' * (V.1 y).2.1)) : ℂ))
  have hgow : (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ B0182.gowersNorm (k + 1) f := by
    refine le_trans ?_ (norm_expect_mul_conj_le_gowersNorm f _ hP₀G)
    simp only [hf]
    rw [hcorrG]
    exact hcorr
  have hf1 : ∀ x, ‖f x‖ ≤ 1 := fun x => by rw [hf]; exact (norm_toCircle _).le
  obtain ⟨H₁, hH₁, hgood₁⟩ := hM i f hf1 hgow
  set Dist : (Fin M → Fin n₀ → ZMod q) → ℝ := fun h' =>
    ∑ π' : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p,
      |AffineInvariantFamily.patternLaw h' V.1 π' -
        A.family.cubeLaw (AffineInvariantFamily.restriction h' V.1 0) π'| with hDist
  set H₂ := univ.filter fun hh : Fin M → G i => Dist (fun t => π (hh t)) ≤ τ with hH₂
  have hsurjc : Function.Surjective (AddMonoidHom.compLeft π (Fin M)) := fun c => by
    choose s hs using hπ
    exact ⟨fun t => s (c t), funext fun t => hs (c t)⟩
  have hbound : N ^ 2 * ((r : ℕ) * (p : ℝ) ^ r / p ^ n₀) / τ ^ 2 ≤ 1 / 4 := by
    have hpn0 : (0 : ℝ) < (p : ℝ) ^ n₀ := by positivity
    have e : N ^ 2 * ((r : ℕ) * (p : ℝ) ^ r / p ^ n₀) / τ ^ 2 =
        N ^ 2 * ((r : ℕ) * (p : ℝ) ^ r) / τ ^ 2 / p ^ n₀ := by ring
    rw [e, div_le_iff₀ hpn0]
    linarith
  have hfilterQ : (3 / 4 : ℝ) ≤
      𝔼 h' : Fin M → Fin n₀ → ZMod q, (if Dist h' ≤ τ then (1 : ℝ) else 0) := by
    have h1 := card_filter_eq_mul_expect (fun h' : Fin M → Fin n₀ → ZMod q => Dist h' ≤ τ)
    have hpos : (0 : ℝ) < Fintype.card (Fin M → Fin n₀ → ZMod q) := by
      exact_mod_cast Fintype.card_pos
    have h2 : (1 - 1 / 4 : ℝ) * Fintype.card (Fin M → Fin n₀ → ZMod q) ≤
        ((univ.filter fun h' : Fin M → Fin n₀ → ZMod q => Dist h' ≤ τ).card : ℝ) := by
      refine le_trans ?_ hV
      exact mul_le_mul_of_nonneg_right (by linarith) hpos.le
    rw [h1] at h2
    nlinarith
  have hcardH₂ : (3 / 4 : ℝ) * Fintype.card (Fin M → G i) ≤ H₂.card := by
    rw [hH₂, card_filter_eq_mul_expect]
    have e := expect_comp_surjective (AddMonoidHom.compLeft π (Fin M)) hsurjc
      (fun h' => if Dist h' ≤ τ then (1 : ℝ) else 0)
    have e' : 𝔼 hh : Fin M → G i, (if Dist (fun t => π (hh t)) ≤ τ then (1 : ℝ) else 0) =
        𝔼 h' : Fin M → Fin n₀ → ZMod q, (if Dist h' ≤ τ then (1 : ℝ) else 0) := e
    rw [e']
    have hpos : (0 : ℝ) ≤ Fintype.card (Fin M → G i) := Nat.cast_nonneg _
    nlinarith
  have hcardG : (Fintype.card (G i) : ℝ) ^ M = Fintype.card (Fin M → G i) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  obtain ⟨hh, hhm⟩ : (H₁ ∩ H₂).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_union_add_card_inter H₁ H₂
    have h2 := Finset.card_le_univ (H₁ ∪ H₂)
    have h1' : ((H₁ ∪ H₂).card : ℝ) + (H₁ ∩ H₂).card = H₁.card + H₂.card := by
      exact_mod_cast h1
    have h2' : ((H₁ ∪ H₂).card : ℝ) ≤ Fintype.card (Fin M → G i) := by exact_mod_cast h2
    rw [hcardG] at hH₁
    have hpos : (0 : ℝ) < Fintype.card (Fin M → G i) := by exact_mod_cast Fintype.card_pos
    have : (0 : ℝ) < (H₁ ∩ H₂).card := by linarith
    exact_mod_cast this
  obtain ⟨hh₁, hh₂⟩ := Finset.mem_inter.1 hhm
  obtain ⟨j, hj1, hjM, P, hP, F, -, hcorrP, hclose⟩ := hgood₁ hh hh₁
  have hD : Dist (fun t => π (hh t)) ≤ τ := (Finset.mem_filter.1 hh₂).2
  have hkey := norm_expect_sub_le_of_surjective A hk ha hb hC0 hC V (fun t => π (hh t)) hD π hπ
    P hP (fun r' => F (WithLp.toLp 2 fun a : Fin M → ZMod m => r' fun t => ((a t).val : ZMod q)))
  simp only [Nat.cast_smul_eq_nsmul] at hkey
  simp only [hf, map_add, map_sum, map_nsmul] at hcorrP hclose
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj1
  have hMR : (j : ℝ) ≤ M := by exact_mod_cast hjM
  have hτC : τ * (1 + 2 * C) ≤ 1 / (2 * j) := by
    rw [hτdef, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hhalf : 1 / (j : ℝ) - 1 / (2 * j) = 1 / (2 * j) := by field_simp; ring
  have hlt : c / (2 * ((j : ℝ) + 1)) < c / j :=
    div_lt_div_of_pos_left hc (by linarith) (by linarith)
  have hden' := hden.ne'
  have hc2 : c * (2 + C * 2 ^ (k + 2)) = 1 / 2 := by
    rw [hcdef]
    field_simp
  have hcj : c / j * (2 + C * 2 ^ (k + 2)) = 1 / (2 * j) := by
    rw [div_mul_eq_mul_div, hc2, div_div]
  linarith [mul_lt_mul_of_pos_left hlt hden, mul_le_mul_of_nonneg_left hclose hden.le]

theorem strongInverseFamilies_necessary (m k : ℕ) [NeZero m] (hk : 2 ≤ k) {ι : Type}
    (G : ι → Type) [∀ i, AddCommGroup (G i)] [∀ i, Fintype (G i)]
    (hmG : ∀ i (g : G i), m • g = 0)
    (h : B0182.Statements.StrongInverse m k G) :
    ∀ p : ℕ, p.Prime → p ∣ m →
      BddAbove (Set.range fun i => Nat.card ((p • ·) '' B0182.Statements.primary
        (G i) p)) ∧
      (p + 2 < k → BddAbove (Set.range fun i =>
        Nat.card (B0182.Statements.primary (G i) p))) := by
  intro p hp _
  have : Fact p.Prime := ⟨hp⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hp2 := hp.two_le
  refine ⟨?_, fun hlt => ?_⟩
  · by_contra hnb
    rw [not_bddAbove_iff] at hnb
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
    have hba : t + 2 + 1 ≤ 1 + p * (t + 2 - 1) := by
      rw [show t + 2 - 1 = t + 1 by omega]
      nlinarith
    refine not_strongInverse_of_surjective (q := p ^ 2) (e := 2) rfl (by norm_num) (by omega)
      le_rfl (by omega) (by omega) hba (PrimeSquare.admissible (t + 2) hk) m G (fun n => ?_) h
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hnb ((p ^ n) ^ m)
    exact ⟨i, exists_surjective_fun_zmod_prime_sq_of_card_lt hm (hmG i) hi⟩
  · by_contra hnb
    rw [not_bddAbove_iff] at hnb
    obtain ⟨t, rfl⟩ : ∃ t, k = p + 3 + t := ⟨k - (p + 3), by omega⟩
    have hba : p + 3 + t + 1 ≤ 2 + p * (p + 3 + t - p - 1) := by
      rw [show p + 3 + t - p - 1 = t + 2 by omega]
      nlinarith
    refine not_strongInverse_of_surjective (q := p) (e := 1) (pow_one p).symm le_rfl (by omega)
      (by norm_num) (by omega) (by omega) hba (PrimeField.admissible (p + 3 + t) (by omega)) m G
      (fun n => ?_) h
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hnb ((p ^ n) ^ m)
    exact ⟨i, exists_surjective_fun_zmod_prime_of_card_lt hm (hmG i) hi⟩

end B0182
