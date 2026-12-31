module

public import B0198.Moment.Means.ColouredMean
public import B0198.Moment.Means.CubeMeanBound
public import B0198.Moment.Means.CandidateCount
public import B0198.Moment.Means.AxisReciprocals

@[expose] public section

noncomputable section

namespace B0198.Moment.Means

open B0198.Arithmetic B0198.Twists B0198.Moment B0198.Moment.Cube B0198.Sums Finset
open scoped BigOperators

theorem rpow_inv_le_of_decay {x A E r s : ℝ} (hx : 0 ≤ x) (hA : 1 ≤ A) (hE : 0 ≤ E)
    (hr : 1 ≤ r) (hrs : r ≤ s) (h : x ≤ A * Real.exp (-E)) :
    x ^ r⁻¹ ≤ A * Real.exp (-E / s) := by
  have hr0 : 0 < r := by linarith
  have hp : (0 : ℝ) ≤ r⁻¹ := by positivity
  calc x ^ r⁻¹ ≤ (A * Real.exp (-E)) ^ r⁻¹ := Real.rpow_le_rpow hx h hp
    _ = A ^ r⁻¹ * Real.exp (-E / r) := by
      rw [Real.mul_rpow (by linarith) (Real.exp_pos _).le, ← Real.exp_mul, div_eq_mul_inv]
    _ ≤ A * Real.exp (-E / s) := by
      apply mul_le_mul _ _ (Real.exp_pos _).le (by linarith)
      · calc A ^ r⁻¹ ≤ A ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hA (inv_le_one_of_one_le₀ hr)
          _ = A := Real.rpow_one A
      · apply Real.exp_le_exp.mpr
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left hE hr0 hrs

theorem mean_decay {k : ℕ} {m N T c K A E B : ℝ} (hm : 0 ≤ m) (hN : 0 ≤ N) (hT : 0 ≤ T)
    (hc : 0 ≤ c) (hA : 1 ≤ A) (hE : 0 ≤ E) (hB : 0 ≤ B)
    (h₁ : m ^ (2 ^ (k + 2)) ≤ N ^ 3 * (T + c)) (h₂ : T ^ (2 ^ k) ≤ K)
    (hK : K ≤ A * Real.exp (-E)) (hcA : c ≤ A * Real.exp (-E)) (hNB : N ≤ Real.exp B) :
    m ≤ 2 * A * Real.exp (3 * B) * Real.exp (-E / 2 ^ (2 * k + 2)) := by
  have hroot := coloured_mean_root hm hN hT hc h₁ h₂
  have hK0 : 0 ≤ K := (pow_nonneg hT _).trans h₂
  have hQ : (1 : ℝ) ≤ 2 ^ (2 * k + 2) := one_le_pow₀ (by norm_num)
  have hr : (1 : ℝ) ≤ 2 ^ (k + 2) := one_le_pow₀ (by norm_num)
  have hrQ : (2 : ℝ) ^ (k + 2) ≤ 2 ^ (2 * k + 2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have e₁ := rpow_inv_le_of_decay hK0 hA hE hQ le_rfl hK
  have e₂ := rpow_inv_le_of_decay hc hA hE hr hrQ hcA
  have e₃ : N ^ (3 * ((2 : ℝ) ^ (k + 2))⁻¹) ≤ Real.exp (3 * B) := by
    have hp : (0 : ℝ) ≤ 3 * ((2 : ℝ) ^ (k + 2))⁻¹ := by positivity
    calc N ^ (3 * ((2 : ℝ) ^ (k + 2))⁻¹) ≤ (Real.exp B) ^ (3 * ((2 : ℝ) ^ (k + 2))⁻¹) :=
          Real.rpow_le_rpow hN hNB hp
      _ = Real.exp (B * (3 * ((2 : ℝ) ^ (k + 2))⁻¹)) := (Real.exp_mul _ _).symm
      _ ≤ Real.exp (3 * B) := by
        apply Real.exp_le_exp.mpr
        have h3 : 3 * ((2 : ℝ) ^ (k + 2))⁻¹ ≤ 3 := by
          have : ((2 : ℝ) ^ (k + 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
          linarith
        nlinarith
  calc m ≤ N ^ (3 * ((2 : ℝ) ^ (k + 2))⁻¹) *
        (K ^ (((2 : ℝ) ^ (2 * k + 2))⁻¹) + c ^ (((2 : ℝ) ^ (k + 2))⁻¹)) := hroot
    _ ≤ Real.exp (3 * B) * (A * Real.exp (-E / 2 ^ (2 * k + 2)) +
        A * Real.exp (-E / 2 ^ (2 * k + 2))) :=
      mul_le_mul e₃ (add_le_add e₁ e₂)
        (add_nonneg (Real.rpow_nonneg hK0 _) (Real.rpow_nonneg hc _)) (Real.exp_pos _).le
    _ = 2 * A * Real.exp (3 * B) * Real.exp (-E / 2 ^ (2 * k + 2)) := by ring

variable {D : Datum}

theorem frame_inverseSizeSum_le (fr : CubeFrame D) (t : ℝ) (hb : 0 < Real.log (Real.log fr.X))
    (hc : ∀ i, 0 ≤ (fr.prefixRecords i).1) (ht : ∀ i, t ≤ cellLevel fr.X (fr.prefixRecords i).1)
    (hA : 0 ≤ fr.recordA.1) (htA : t ≤ cellLevel fr.X fr.recordA.1)
    (hB : 0 ≤ fr.recordB.1) (htB : t ≤ cellLevel fr.X fr.recordB.1) :
    inverseSizeSum fr.prefixAxes + inverseSize fr.axisA.carrier + inverseSize fr.axisB.carrier ≤
      (fr.k + 2) * Real.exp (-Real.exp t) := by
  have h1 := inverseSizeSum_prefixAxes_le fr t hb hc ht
  have h2 := inverseSize_paddedAxis_le D fr.X fr.recordA.1 t hb hA htA
  have h3 := inverseSize_paddedAxis_le D fr.X fr.recordB.1 t hb hB htB
  change inverseSizeSum fr.prefixAxes + inverseSize (paddedAxis D fr.X fr.recordA.1).carrier +
    inverseSize (paddedAxis D fr.X fr.recordB.1).carrier ≤ _
  linarith

theorem specified_mean_decay (hcube : CubePhase) (hcorner : MissingCornerClosure)
    (fr : CubeFrame D) (spec : Specification fr)
    (F₀ : B0198.Cohomology.RelativeGroup (localL D.F D.L) →+ B0198.Cohomology.Circle)
    {C E : Type} [Fintype C] [Fintype E] [Nonempty C] [Nonempty E]
    (c : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → C)
    (d : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisB.carrier → E)
    (Zf : Points fr.prefixAxes → Points fr.prefixAxes → fr.axisA.carrier → Gal(D.L/D.F) →
      B0198.RamifiedCharacters.Extension (PrefixRing D fr.d.lattice fr.k))
    (hZ : IsControlFamily fr spec c d Zf) (hk : 7 ≤ fr.k)
    (hfirst : fr.IsFirstEligible spec.column) (hlifts : spec.lifts ≠ [])
    (hF₀ : IsHalfCountCharacter D.F D.L F₀) (hrel : B0198.Cohomology.Statements.RelativePhase)
    (K : Points fr.prefixAxes → Points fr.prefixAxes → Points fr.prefixAxes → ℝ)
    (hK0 : ∀ y x z, 0 ≤ K y x z)
    (hK : ∀ y x z, apart fr.prefixAxes x y → apart fr.prefixAxes z y → apart fr.prefixAxes x z →
      majorant (derivative fr.prefixAxes (fun x' a b => endpointSign fr spec Zf x' y a b) x z)
        (K y x z))
    {A Eₓ B : ℝ} (hA : 1 ≤ A) (hE : 0 ≤ Eₓ) (hB : 0 ≤ B)
    (hcard : (Fintype.card (C × E) : ℝ) ≤ Real.exp B)
    (hKmean : (𝔼 y, 𝔼 x, 𝔼 z, K y x z) + 3 * inverseSizeSum fr.prefixAxes ≤ A * Real.exp (-Eₓ))
    (hweight : inverseSizeSum fr.prefixAxes + inverseSize fr.axisA.carrier +
      inverseSize fr.axisB.carrier ≤ A * Real.exp (-Eₓ)) :
    ‖mean fr.prefixAxes (specifiedPhase fr spec F₀)‖ ≤
      2 * A * Real.exp (3 * B) * Real.exp (-Eₓ / 2 ^ (2 * fr.k + 2)) := by
  obtain ⟨T, hT, h₁, h₂⟩ := specified_mean_bound hcube hcorner fr spec F₀
    (fun e => exists_padding fr.k fr.X e) c d Zf hZ hk hfirst hlifts hF₀ hrel K hK0 hK
  have hlen : fr.prefixAxes.length = fr.k := length_axisList _ _
  rw [hlen] at h₁ h₂
  have hc0 : 0 ≤ inverseSizeSum fr.prefixAxes + inverseSize fr.axisA.carrier +
      inverseSize fr.axisB.carrier := by
    have h1 : 0 ≤ inverseSizeSum fr.prefixAxes := by
      unfold inverseSizeSum
      exact List.sum_nonneg fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
        exact inv_nonneg.mpr (Nat.cast_nonneg _)
    have h2 : 0 ≤ inverseSize fr.axisA.carrier := inv_nonneg.mpr (Nat.cast_nonneg _)
    have h3 : 0 ≤ inverseSize fr.axisB.carrier := inv_nonneg.mpr (Nat.cast_nonneg _)
    linarith
  exact mean_decay (norm_nonneg _) (Nat.cast_nonneg _) hT hc0 hA hE hB
    (h₁.trans_eq (by ring)) h₂ hKmean hweight hcard

end B0198.Moment.Means
