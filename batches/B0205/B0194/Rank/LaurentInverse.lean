module

public import B0194.Rank.LaurentRank
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public noncomputable section

namespace B0194

variable {U : Type*} [Ring U]

def shiftedPowerSeries (x : ℤ → U) (d : ℤ) : PowerSeries U :=
  PowerSeries.mk fun i => x (d + i)

def shiftCoefficients (F : PowerSeries U) (d i : ℤ) : U :=
  if i < d then 0 else PowerSeries.coeff (i - d).toNat F

theorem shiftCoefficients_apply (F : PowerSeries U) (d : ℤ) (i : ℕ) :
    shiftCoefficients F d (d + i) = PowerSeries.coeff i F := by
  simp [shiftCoefficients]

theorem shiftCoefficients_shiftedPowerSeries (x : ℤ → U) (d : ℤ)
    (hx : ∀ i, i < d → x i = 0) : shiftCoefficients (shiftedPowerSeries x d) d = x := by
  ext i
  by_cases hi : i < d
  · rw [shiftCoefficients, ite_eq_left hi, hx i hi]
  · rw [shiftCoefficients, ite_eq_right hi, shiftedPowerSeries, PowerSeries.coeff_mk]
    congr 1
    omega

theorem laurentProduct_shiftCoefficients (F V : PowerSeries U) (d e : ℤ) (a b : ℕ)
    (ha : -(a : ℤ) ≤ d) (hb : -(b : ℤ) ≤ e) :
    laurentProduct (shiftCoefficients F d) (shiftCoefficients V e) a b =
      shiftCoefficients (F * V) (d + e) := by
  ext i
  let S := Finset.Icc (-(b : ℤ)) (i + a)
  let T := Finset.Icc e (i - d)
  let f := fun k => shiftCoefficients F d (i - k) * shiftCoefficients V e k
  have he : ∑ k ∈ T, f k = ∑ k ∈ S, f k := by
    refine Finset.sum_subset ?_ ?_
    · intro k hk
      obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨hb.trans hl, by omega⟩
    · intro k _ hk
      by_cases h : k < e
      · simp [f, shiftCoefficients, h]
      · have ht : i - k < d := by
          by_contra ht
          exact hk (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        simp [f, shiftCoefficients, ht]
  change ∑ k ∈ S, f k = _
  rw [← he, shiftCoefficients]
  split_ifs with hi
  · have ht : T = ∅ := Finset.Icc_eq_empty (by omega)
    rw [ht, Finset.sum_empty]
  rw [PowerSeries.coeff_mul]
  symm
  refine Finset.sum_bij (fun (t : ℕ × ℕ) _ => e + t.2) ?_ ?_ ?_ ?_
  · intro t ht
    have hh := Finset.mem_antidiagonal.mp ht
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro t ht s hs h
    have ht' := Finset.mem_antidiagonal.mp ht
    have hs' := Finset.mem_antidiagonal.mp hs
    exact Prod.ext (by omega) (by omega)
  · intro k hk
    obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hk
    refine ⟨((i - k - d).toNat, (k - e).toNat), Finset.mem_antidiagonal.mpr ?_, ?_⟩
    · dsimp only
      omega
    · dsimp only
      omega
  · intro t ht
    have hh := Finset.mem_antidiagonal.mp ht
    have ht' : i - (e + t.2) = d + t.1 := by omega
    dsimp only [f]
    rw [ht', shiftCoefficients_apply, shiftCoefficients_apply]

theorem powerSeries_invOfUnit_mem (S : Subring U) (F : PowerSeries U) (u : Uˣ)
    (hu : (↑u⁻¹ : U) ∈ S) (hf : ∀ n, PowerSeries.coeff n F ∈ S) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.invOfUnit F u) ∈ S := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [PowerSeries.coeff_invOfUnit]
    split_ifs with hn
    · exact hu
    apply S.mul_mem (S.neg_mem hu)
    refine S.sum_mem fun t _ => ?_
    split_ifs with h
    · exact S.mul_mem (hf _) (ih _ h)
    · exact S.zero_mem

theorem exists_laurentInverse (X : ℤ → U) (d : ℤ) (hd : ∀ i, i < d → X i = 0)
    (u : Uˣ) (hu : X d = u) :
    ∃ Y : ℤ → U, (∀ i, i < -d → Y i = 0) ∧ Y (-d) = ↑u⁻¹ ∧
      (∀ i, laurentProduct X Y d.natAbs d.natAbs i = if i = 0 then 1 else 0) ∧
      (∀ i, laurentProduct Y X d.natAbs d.natAbs i = if i = 0 then 1 else 0) ∧
      ∀ S : Subring U, (∀ i, X i ∈ S) → (↑u⁻¹ : U) ∈ S → ∀ i, Y i ∈ S := by
  let F := shiftedPowerSeries X d
  let V := PowerSeries.invOfUnit F u
  have hf : PowerSeries.constantCoeff F = u := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa [F, shiftedPowerSeries] using hu
  have he : shiftCoefficients F d = X := shiftCoefficients_shiftedPowerSeries X d hd
  have ho (i : ℤ) : shiftCoefficients (1 : PowerSeries U) 0 i = if i = 0 then 1 else 0 := by
    rw [shiftCoefficients, PowerSeries.coeff_one]
    split_ifs <;> first | rfl | omega
  refine ⟨shiftCoefficients V (-d), fun i hi => ite_eq_left hi, ?_, ?_, ?_, ?_⟩
  · simp [shiftCoefficients, V, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · intro i
    have ht := laurentProduct_shiftCoefficients F V d (-d) d.natAbs d.natAbs
      (by omega) (by omega)
    rw [he, add_neg_cancel, show F * V = 1 from PowerSeries.mul_invOfUnit F u hf] at ht
    rw [ht, ho]
  · intro i
    have ht := laurentProduct_shiftCoefficients V F (-d) d d.natAbs d.natAbs
      (by omega) (by omega)
    rw [he, neg_add_cancel, show V * F = 1 from PowerSeries.invOfUnit_mul F u hf] at ht
    rw [ht, ho]
  · intro S hS hU i
    rw [shiftCoefficients]
    split_ifs
    · exact S.zero_mem
    exact powerSeries_invOfUnit_mem S F u hU (fun n => by
      simp only [F, shiftedPowerSeries, PowerSeries.coeff_mk]
      exact hS _) _

end B0194
