module

public import B0189.Haemers.CodePower

@[expose] public section

noncomputable section

namespace B0189

open Statements Matrix
open scoped ComplexOrder Kronecker

open Filter Topology

variable {G : Graph} {u : Graph → ℝ}

theorem eventually_lt_rate (hg : 0 < G.n)
    (hu : ∀ D H : Graph, 0 < H.n → ∀ m : ℕ,
      ClassicalCohomomorphism (edgeless m) (strongProduct D H) →
      (m : ℝ) / haemersBound H ≤ u D)
    {t : ℝ} (ht : 1 ≤ t) (hlt : t < relativeCapacity ClassicalCohomomorphism haemersBound G) :
    ∀ᶠ k : ℕ in atTop, t < u (strongPower G k) ^ (k : ℝ)⁻¹ := by
  obtain ⟨a, m, H, ha, hh, hf, he⟩ := exists_classicalCode_of_lt
    (zero_le_one.trans ht) hlt
  have hp := one_pos.trans_le (one_le_haemersBound hh)
  have he' := (lt_div_iff₀ hp).mpr he
  filter_upwards [eventually_pow_lt_div ht ha he', eventually_gt_atTop 0] with k hk hk'
  let b := k / a
  have hc : ClassicalCohomomorphism (edgeless (m ^ b))
      (strongProduct (strongPower G k) (strongPower H b)) := by
    have hc' := classical_power_padding hg hf b (k % a)
    rwa [show a * b + k % a = k from Nat.div_add_mod k a] at hc'
  have hb : 0 < (strongPower H b).n := by rw [order_strongPower]; positivity
  have h₁ := hu _ _ hb _ hc
  have h₂ := haemersBound_strongPower_le H b
  rw [div_pow] at hk
  rw [Nat.cast_pow] at h₁
  have h₃ := hk.trans_le ((div_le_div_of_nonneg_left (pow_nonneg (Nat.cast_nonneg m) b)
    (one_pos.trans_le (one_le_haemersBound hb)) h₂).trans h₁)
  have ht' := zero_le_one.trans ht
  have h₄ := Real.rpow_lt_rpow (pow_nonneg ht' k) h₃ (by positivity : 0 < (k : ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast ht' hk'.ne'] at h₄

theorem rate_limit (hg : 0 < G.n)
    (hu : ∀ D H : Graph, 0 < H.n → ∀ m : ℕ,
      ClassicalCohomomorphism (edgeless m) (strongProduct D H) →
      (m : ℝ) / haemersBound H ≤ u D)
    (hv : u ≤ relativeCapacity ClassicalCohomomorphism haemersBound) :
    Tendsto (fun k : ℕ => u (strongPower G k) ^ (k : ℝ)⁻¹) atTop
      (𝓝 (relativeCapacity ClassicalCohomomorphism haemersBound G)) := by
  have hl (k : ℕ) : 1 ≤ u (strongPower G k) := by
    have hp : 0 < (strongProduct (strongPower G k) (edgeless 1)).n := by
      have h' : 0 < (strongPower G k).n := by rw [order_strongPower]; positivity
      change 0 < Fintype.card (Fin (strongPower G k).n × Fin 1)
      exact Fintype.card_pos_iff.mpr ⟨⟨⟨0, h'⟩, 0⟩⟩
    have hm := hu (strongPower G k) (edgeless 1) one_pos 1
      ⟨fun _ => ⟨0, hp⟩, fun i j hij => (hij (Subsingleton.elim (α := Fin 1) i j)).elim⟩
    have hh := haemersBound_strongPower_le G 0
    rw [strongPower, pow_zero] at hh
    refine le_trans ?_ hm
    rw [le_div_iff₀ (one_pos.trans_le (one_le_haemersBound one_pos)), one_mul, Nat.cast_one]
    exact hh
  refine tendsto_order.mpr ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rcases lt_or_ge t 1 with h | h
    · exact Eventually.of_forall fun k => h.trans_le (Real.one_le_rpow (hl k) (by positivity))
    · exact eventually_lt_rate hg hu h ht
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have h := hv (strongPower G k)
    rw [relativeCapacity_power] at h
    have hpos := zero_le_one.trans (one_le_relativeCapacity hg)
    exact lt_of_le_of_lt (Real.rpow_le_rpow (zero_le_one.trans (hl k)) h
      (by positivity : 0 ≤ (k : ℝ)⁻¹))
      (by rwa [Real.pow_rpow_inv_natCast hpos hk.ne'])

end B0189

end
