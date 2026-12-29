module

public import B0177.Rank.Field

@[expose] public section

namespace B0177

open Matrix

theorem isVonNeumannRegular_rat : IsVonNeumannRegular ℚ := by
  intro a
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  · exact ⟨a⁻¹, by rw [mul_inv_cancel₀ ha, one_mul]⟩

theorem isVonNeumannRegular_rat_prod : IsVonNeumannRegular (ℚ × ℚ) := by
  rintro ⟨a, b⟩
  obtain ⟨x, hx⟩ := isVonNeumannRegular_rat a
  obtain ⟨y, hy⟩ := isVonNeumannRegular_rat b
  exact ⟨(x, y), Prod.ext hx hy⟩

theorem isRingEpi_of_surjective {R S : Type} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) : IsRingEpi f := by
  intro W _ g h hgh
  ext x
  obtain ⟨y, rfl⟩ := hf x
  exact RingHom.congr_fun hgh y

theorem nonfaithful_envelopes : Criteria.NonfaithfulEnvelopes := by
  refine ⟨(fieldRank ℚ).comap (RingHom.fst ℚ ℚ), fieldRank ℚ, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fieldRank_isFaithful, SylvesterRank.comap_inducedBy _ _, fun _ => rfl, isVonNeumannRegular_rat,
    isVonNeumannRegular_rat_prod,
    isRingEpi_of_surjective _ fun x => ⟨(x, 0), rfl⟩,
    isRingEpi_of_surjective _ fun x => ⟨x, rfl⟩, ?_⟩
  rintro ⟨g, hg⟩
  have h₁ : g ((0, 1) : ℚ × ℚ).1 = ((0, 1) : ℚ × ℚ) := RingHom.congr_fun hg (0, 1)
  rw [show ((0, 1) : ℚ × ℚ).1 = 0 from rfl, map_zero] at h₁
  have h₂ := congrArg Prod.snd h₁
  norm_num at h₂

end B0177
