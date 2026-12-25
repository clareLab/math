module

public import B0059.ControlledPhase.Witness
public import B0059.ControlledPhase.GramBound

@[expose] public section

namespace B0059

open Matrix Statements
open scoped Kronecker

noncomputable section

theorem normA_eq_gram (K : Matrix (Fin 4) (Fin 4) ℂ) :
    normA K = (∑ j, ((Kᴴ * K) j j).re) / 4 := by
  rw [normA, Finset.sum_comm]
  simp only [gram_diag_re]

theorem normB_eq_gram (L : Matrix Target Target ℂ) :
    normB L = (∑ w, ((Lᴴ * L) w w).re) / 64 := by
  rw [normB, Finset.sum_comm]
  simp only [gram_diag_re]

theorem sum_normA_le {ιK : Type} (sK : Finset ιK) (K : ιK → Matrix (Fin 4) (Fin 4) ℂ)
    (hK : ∀ j, ∑ l ∈ sK, (((K l)ᴴ * K l) j j).re ≤ 1) : ∑ l ∈ sK, normA (K l) ≤ 1 := by
  simp only [normA_eq_gram, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have h := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => hK j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [div_le_one (by norm_num)]
  push_cast at h
  linarith

theorem sum_normB_le {ιL : Type} (sL : Finset ιL) (L : ιL → Matrix Target Target ℂ)
    (hL : ∀ w, ∑ m ∈ sL, (((L m)ᴴ * L m) w w).re ≤ 1) : ∑ m ∈ sL, normB (L m) ≤ 1 := by
  simp only [normB_eq_gram, ← Finset.sum_div]
  rw [Finset.sum_comm]
  have h := Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset Target)) => hL w
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [div_le_one (by norm_num)]
  push_cast at h
  linarith

theorem abs_phaseOverlap_sub_le (K : Matrix (Fin 4) (Fin 4) ℂ) (L : Matrix Target Target ℂ)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    [Decidable (normB L - sqNorm (phaseCoeffs L) ≤ θ * normB L)] :
    |phaseOverlap K L - (1 - θ) * productTrace K L| ≤
      (1 - θ) * productTrace K L +
        θ * (if normB L - sqNorm (phaseCoeffs L) ≤ θ * normB L then phaseOverlap K L else 0) := by
  have hs0 := (phaseOverlap_le K L).1
  have hs2 := phaseOverlap_le_productTrace K L
  have hν0 : 0 ≤ productTrace K L := mul_nonneg (normA_nonneg K) (normB_nonneg L)
  rw [abs_le]
  constructor
  · split_ifs <;> nlinarith
  · split_ifs with hG
    · nlinarith
    · push Not at hG
      have h1 := (phaseOverlap_le K L).2
      have hk := sqNorm_diagHalf_le K
      have hp := normA_nonneg K
      have he0 := sqNorm_nonneg (phaseCoeffs L)
      have hk0 := sqNorm_nonneg (diagHalf K)
      have h2 : phaseOverlap K L ≤ 2 * normA K * sqNorm (phaseCoeffs L) := by nlinarith
      have h3 : phaseOverlap K L ≤ 2 * (1 - θ) * productTrace K L := by
        rw [productTrace]
        nlinarith
      linarith

theorem diag_sq_le (L : Matrix Target Target ℂ) (w : Target) :
    ‖L w w‖ ^ 2 ≤ ((Lᴴ * L) w w).re := by
  rw [gram_diag_re]
  exact Finset.single_le_sum (f := fun v => ‖L v w‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ w)

theorem diagHalf_diag_le (K : Matrix (Fin 4) (Fin 4) ℂ) (j : Fin 4) :
    ‖diagHalf K j‖ ^ 2 ≤ ((Kᴴ * K) j j).re / 4 := by
  rw [norm_diagHalf_sq, gram_diag_re]
  gcongr
  exact Finset.single_le_sum (f := fun v => ‖K v j‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)

theorem sum_abs_robustWitness_ad_le {ιK ιL : Type} (sK : Finset ιK) (sL : Finset ιL)
    (K : ιK → Matrix (Fin 4) (Fin 4) ℂ) (L : ιL → Matrix Target Target ℂ)
    (hK : ∀ j, ∑ l ∈ sK, (((K l)ᴴ * K l) j j).re ≤ 1)
    (hL : ∀ w, ∑ m ∈ sL, (((L m)ᴴ * L m) w w).re ≤ 1) :
    ∑ l ∈ sK, ∑ m ∈ sL, |phaseOverlap (K l) (L m) - (1 - 1 / 65536) * productTrace (K l) (L m)|
      ≤ 1 := by
  set θ : ℝ := 1 / 65536 with hθ
  set G := sL.filter fun m => normB (L m) - sqNorm (phaseCoeffs (L m)) ≤ θ * normB (L m) with hG
  have hp := sum_normA_le sK K hK
  have hq := sum_normB_le sL L hL
  have hN : ∑ l ∈ sK, ∑ m ∈ sL, productTrace (K l) (L m) ≤ 1 := by
    simp only [productTrace, ← Finset.mul_sum, ← Finset.sum_mul]
    have h0 : 0 ≤ ∑ m ∈ sL, normB (L m) := Finset.sum_nonneg fun m _ => normB_nonneg _
    have h0' : 0 ≤ ∑ l ∈ sK, normA (K l) := Finset.sum_nonneg fun l _ => normA_nonneg _
    nlinarith
  have hmat : ∑ l ∈ sK, ∑ m ∈ G, ‖∑ j, star (star (phaseCoeffs (L m) j)) * diagHalf (K l) j‖ ^ 2 ≤
      23 / 50 * (1089 / 1024) := by
    refine sum_sq_inner_le_of_phase_bound sK G (fun l => diagHalf (K l))
      (fun m => star (phaseCoeffs (L m))) _ (by norm_num) (fun j => ?_) (fun w => ?_)
    · calc ∑ l ∈ sK, ‖diagHalf (K l) j‖ ^ 2 ≤ ∑ l ∈ sK, (((K l)ᴴ * K l) j j).re / 4 :=
            Finset.sum_le_sum fun l _ => diagHalf_diag_le (K l) j
        _ ≤ 1 / 4 := by
            rw [← Finset.sum_div]
            linarith [hK j]
    · have hb : ∀ m ∈ G,
          ‖∑ j, phaseCoeffs (L m) j * phase w j - L m w w‖ ^ 2 ≤ 64 * (θ * normB (L m)) := by
        intro m hm
        rw [norm_sub_rev]
        refine (proj_bound (L m) w).trans ?_
        have := (Finset.mem_filter.mp hm).2
        linarith
      have hgd : ∀ m, ‖∑ j, phaseCoeffs (L m) j * phase w j‖ ^ 2 ≤
          33 / 32 * ‖L m w w‖ ^ 2 + 33 * ‖∑ j, phaseCoeffs (L m) j * phase w j - L m w w‖ ^ 2 := by
        intro m
        have h1 := norm_add_le (L m w w) (∑ j, phaseCoeffs (L m) j * phase w j - L m w w)
        rw [add_sub_cancel] at h1
        have h2 := norm_nonneg (L m w w)
        have h3 := norm_nonneg (∑ j, phaseCoeffs (L m) j * phase w j - L m w w)
        have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖L m w w‖ / 32 - ‖∑ j, phaseCoeffs (L m) j * phase w j - L m w w‖)]
      simp only [Pi.star_apply, star_star]
      calc ∑ m ∈ G, ‖∑ j, phaseCoeffs (L m) j * phase w j‖ ^ 2
          ≤ ∑ m ∈ G, (33 / 32 * ‖L m w w‖ ^ 2 +
              33 * ‖∑ j, phaseCoeffs (L m) j * phase w j - L m w w‖ ^ 2) :=
            Finset.sum_le_sum fun m _ => hgd m
        _ ≤ ∑ m ∈ G, (33 / 32 * (((L m)ᴴ * L m) w w).re + 33 * (64 * (θ * normB (L m)))) :=
            Finset.sum_le_sum fun m hm =>
              add_le_add (mul_le_mul_of_nonneg_left (diag_sq_le (L m) w) (by norm_num))
                (mul_le_mul_of_nonneg_left (hb m hm) (by norm_num))
        _ ≤ ∑ m ∈ sL, (33 / 32 * (((L m)ᴴ * L m) w w).re + 33 * (64 * (θ * normB (L m)))) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro m _ _
            have h0 : 0 ≤ (((L m)ᴴ * L m) w w).re := by
              rw [gram_diag_re]
              exact Finset.sum_nonneg fun _ _ => sq_nonneg _
            have h1 := normB_nonneg (L m)
            have h2 : 0 ≤ θ := by rw [hθ]; norm_num
            nlinarith [mul_nonneg h2 h1]
        _ ≤ 1089 / 1024 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
              ← Finset.mul_sum]
            have := hL w
            rw [hθ]
            nlinarith
  have hsG : ∑ l ∈ sK, ∑ m ∈ G, phaseOverlap (K l) (L m) ≤ 2 * (23 / 50 * (1089 / 1024)) := by
    have e : ∀ l m, phaseOverlap (K l) (L m) =
        2 * ‖∑ j, star (star (phaseCoeffs (L m) j)) * diagHalf (K l) j‖ ^ 2 := by
      intro l m
      rw [phaseOverlap]
      congr 3
      exact Finset.sum_congr rfl fun j _ => by rw [star_star, mul_comm]
    simp only [e, ← Finset.mul_sum]
    linarith
  have hθ0 : 0 ≤ θ := by rw [hθ]; norm_num
  have hθ1 : θ ≤ 1 := by rw [hθ]; norm_num
  have hpt := fun l m => abs_phaseOverlap_sub_le (K l) (L m) θ hθ0 hθ1
  calc ∑ l ∈ sK, ∑ m ∈ sL, |phaseOverlap (K l) (L m) - (1 - 1 / 65536) * productTrace (K l) (L m)|
      ≤ ∑ l ∈ sK, ∑ m ∈ sL, ((1 - θ) * productTrace (K l) (L m) +
          θ * (if normB (L m) - sqNorm (phaseCoeffs (L m)) ≤ θ * normB (L m) then
            phaseOverlap (K l) (L m) else 0)) :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m _ => hpt l m
    _ = (1 - θ) * ∑ l ∈ sK, ∑ m ∈ sL, productTrace (K l) (L m) +
          θ * ∑ l ∈ sK, ∑ m ∈ G, phaseOverlap (K l) (L m) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hG, Finset.sum_filter]
    _ ≤ 1 := by
        rw [hθ]
        nlinarith

end

end B0059
