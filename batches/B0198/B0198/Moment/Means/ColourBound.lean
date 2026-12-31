module

public import B0198.Moment.Means.ColourCounts
public import B0198.Moment.Means.SeparatingSize

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube NumberField
open B0198.RamifiedCharacters (Extension)

variable {D : Datum}

theorem card_separatingSet_le (hbig : Arith.IsEnlargedAll) (htame : Local.TameGeneratorVanishing)
    (d : LowDatum D) (Z : Finset (PrimeIdeal D.F)) :
    (separatingSet d (Z : Set (PrimeIdeal D.F))).card ≤
      (Nat.card (Residue D d.lattice 1) + 1) * Z.card +
        Nat.card (tameCocycles d ∅) *
          Nat.card (B0198.RamifiedCharacters.powerClasses D.F 2 (enlargedSet D)) := by
  have h := two_pow_card_separatingSet_le hbig htame d Z
  have h1 := (card_tameCocycles_le hbig htame d Z).2
  have h2 := (card_tameCharacters_le (D := D) hbig htame Z).2
  set V := Nat.card (Residue D d.lattice 1)
  set H₀ := Nat.card (tameCocycles d ∅)
  set Q := Nat.card (B0198.RamifiedCharacters.powerClasses D.F 2 (enlargedSet D))
  set s := (separatingSet d (Z : Set (PrimeIdeal D.F))).card
  set z := Z.card
  have hV : V ^ z ≤ 2 ^ (V * z) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left V.lt_two_pow_self.le z
  have hH : H₀ * Q < 2 ^ (H₀ * Q) := (H₀ * Q).lt_two_pow_self
  have hlt : 2 ^ s < 2 ^ ((V + 1) * z + H₀ * Q) := by
    calc 2 ^ s ≤ Nat.card (tameCocycles d (Z : Set (PrimeIdeal D.F))) *
          Nat.card (tameCharacters (D := D) (Z : Set (PrimeIdeal D.F))) := h
      _ ≤ (V ^ z * H₀) * (2 ^ z * Q) := Nat.mul_le_mul h1 h2
      _ = (V ^ z * 2 ^ z) * (H₀ * Q) := by ring
      _ ≤ (2 ^ (V * z) * 2 ^ z) * (H₀ * Q) := by gcongr
      _ < (2 ^ (V * z) * 2 ^ z) * 2 ^ (H₀ * Q) :=
          Nat.mul_lt_mul_of_pos_left hH (by positivity)
      _ = 2 ^ ((V + 1) * z + H₀ * Q) := by rw [← pow_add, ← pow_add]; ring_nf
  exact ((Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt).le

theorem colour_count_le (hbig : Arith.IsEnlargedAll) (htame : Local.TameGeneratorVanishing)
    (fr : CubeFrame D) (J : ℕ) (N : PrimeIdeal D.F → ℕ) :
    (Nat.card (EndpointColour fr J N) : ℝ) ^ 2 ≤ Real.exp (2 * (|Real.log
      ((J * Nat.card (UnramifiedCharacters D.L (enlargedSet D)) * ∏ p ∈ enlargedSet D, N p : ℕ) :
        ℝ)| + (((1 + Nat.card (tameCocycles fr.d ∅) *
          Nat.card (B0198.RamifiedCharacters.powerClasses D.F 2 (enlargedSet D)) +
          2 * Fintype.card (InfinitePlace D.F) + 4 * fr.k : ℕ) : ℝ) +
        ((Nat.card (Residue D fr.d.lattice 1) + 3 : ℕ) : ℝ) * fr.inactive.card) *
        |Real.log (Nat.card (Extension (PrefixRing D fr.d.lattice fr.k)))|)) := by
  obtain ⟨-, hle⟩ := card_endpointColour_le fr J N
  have hs := card_separatingSet_le hbig htame fr.d fr.inactive
  set V := Nat.card (Residue D fr.d.lattice 1)
  set H := Nat.card (tameCocycles fr.d ∅) *
    Nat.card (B0198.RamifiedCharacters.powerClasses D.F 2 (enlargedSet D))
  set K₁ := J * Nat.card (UnramifiedCharacters D.L (enlargedSet D)) * ∏ p ∈ enlargedSet D, N p
  set NX := Nat.card (Extension (PrefixRing D fr.d.lattice fr.k))
  set s := (separatingSet fr.d (fr.inactive : Set (PrimeIdeal D.F))).card
  set z := fr.inactive.card
  set m := Fintype.card (InfinitePlace D.F)
  set e := 1 + s + 2 * m + 2 * z + 4 * fr.k
  set c := Nat.card (EndpointColour fr J N)
  have hle' : c ≤ K₁ * NX ^ e := by
    calc c ≤ _ := hle
      _ = K₁ * NX ^ e := by ring
  have hpos : 0 ≤ Real.exp (2 * (|Real.log (K₁ : ℝ)| + (((1 + H + 2 * m + 4 * fr.k : ℕ) : ℝ) +
      ((V + 3 : ℕ) : ℝ) * z) * |Real.log (NX : ℝ)|)) := (Real.exp_pos _).le
  rcases Nat.eq_zero_or_pos c with hc | hc
  · rw [hc, Nat.cast_zero, zero_pow two_ne_zero]
    exact hpos
  have hK₁ : 0 < K₁ := by
    rcases Nat.eq_zero_or_pos K₁ with h | h
    · rw [h, zero_mul] at hle'
      omega
    · exact h
  have hNX : 0 < NX := by
    rcases Nat.eq_zero_or_pos NX with h | h
    · rw [h, zero_pow (by omega), mul_zero] at hle'
      omega
    · exact h
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hK₁R : (0 : ℝ) < K₁ := by exact_mod_cast hK₁
  have hNXR : (1 : ℝ) ≤ NX := by exact_mod_cast hNX
  have hlogc : Real.log (c : ℝ) ≤ Real.log (K₁ : ℝ) + e * Real.log (NX : ℝ) := by
    have h1 : (c : ℝ) ≤ (K₁ : ℝ) * (NX : ℝ) ^ e := by exact_mod_cast hle'
    have h2 := Real.log_le_log (by linarith) h1
    rwa [Real.log_mul hK₁R.ne' (pow_pos (by linarith) e).ne', Real.log_pow] at h2
  have hlogNX : 0 ≤ Real.log (NX : ℝ) := Real.log_nonneg hNXR
  have he : (e : ℝ) ≤ ((1 + H + 2 * m + 4 * fr.k : ℕ) : ℝ) + ((V + 3 : ℕ) : ℝ) * z := by
    have hsR : (s : ℝ) ≤ ((V : ℝ) + 1) * z + H := by exact_mod_cast hs
    push_cast
    simp only [e]
    push_cast
    nlinarith
  have hbound : 2 * Real.log (c : ℝ) ≤ 2 * (|Real.log (K₁ : ℝ)| +
      (((1 + H + 2 * m + 4 * fr.k : ℕ) : ℝ) + ((V + 3 : ℕ) : ℝ) * z) * |Real.log (NX : ℝ)|) := by
    rw [abs_of_nonneg hlogNX]
    have := mul_le_mul_of_nonneg_right he hlogNX
    have := le_abs_self (Real.log (K₁ : ℝ))
    linarith
  calc (c : ℝ) ^ 2 = Real.exp (Real.log (c : ℝ)) ^ 2 := by rw [Real.exp_log (by linarith)]
    _ = Real.exp (2 * Real.log (c : ℝ)) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr hbound

end B0198.Moment.Means
