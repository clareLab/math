module

public import B0092.Sofic.Minors
public import B0092.Orth.Main
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

namespace B0092

open Finset Matrix B0034 B0034.Statements B0092.Statements Real

universe u

attribute [local instance] Matrix.frobeniusNormedAddCommGroup

section Norms

variable {n : ℕ}

theorem hsNorm_eq_norm_mul (X : Matrix (Fin n) (Fin n) ℝ) :
    hsNorm X = ‖X‖ * (Real.sqrt n)⁻¹ := by
  have h0 : 0 ≤ ∑ i, ∑ j, X i j ^ 2 := sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  rw [hsNorm, div_eq_mul_inv, Real.sqrt_mul h0, Real.sqrt_inv, Matrix.frobenius_norm_def,
    ← Real.sqrt_eq_rpow]
  congr 2
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

theorem hsNorm_nonneg (X : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ hsNorm X := Real.sqrt_nonneg _

theorem hsNorm_add_le (X Y : Matrix (Fin n) (Fin n) ℝ) : hsNorm (X + Y) ≤ hsNorm X + hsNorm Y := by
  rw [hsNorm_eq_norm_mul, hsNorm_eq_norm_mul, hsNorm_eq_norm_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le X Y) (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem hsNorm_sub_comm (X Y : Matrix (Fin n) (Fin n) ℝ) : hsNorm (X - Y) = hsNorm (Y - X) := by
  rw [hsNorm_eq_norm_mul, hsNorm_eq_norm_mul, norm_sub_rev]

theorem hsNorm_sub_le_sub_add (X Y Z : Matrix (Fin n) (Fin n) ℝ) :
    hsNorm (X - Z) ≤ hsNorm (X - Y) + hsNorm (Y - Z) := by
  have := hsNorm_add_le (X - Y) (Y - Z)
  rwa [sub_add_sub_cancel] at this

theorem hsNorm_mul_left (O X : Matrix (Fin n) (Fin n) ℝ) (hO : Oᵀ * O = 1) :
    hsNorm (O * X) = hsNorm X := by
  simp only [hsNorm]
  congr 2
  rw [sum_comm, sum_comm (f := fun i j => X i j ^ 2)]
  exact sum_congr rfl fun j _ => sum_sq_mulVec_of_orthogonal O hO fun k => X k j

theorem hsNorm_mul_right (X O : Matrix (Fin n) (Fin n) ℝ) (hO : O * Oᵀ = 1) :
    hsNorm (X * O) = hsNorm X := by
  simp only [hsNorm]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  have h := sum_sq_mulVec_of_orthogonal Oᵀ (by rw [transpose_transpose]; exact hO) (X i)
  rw [mulVec_transpose] at h
  exact h

theorem hsNorm_mul_sub_mul_le (X Y U V : Matrix (Fin n) (Fin n) ℝ) (hY : Y * Yᵀ = 1)
    (hU : Uᵀ * U = 1) : hsNorm (X * Y - U * V) ≤ hsNorm (X - U) + hsNorm (Y - V) := by
  have e : X * Y - U * V = (X - U) * Y + U * (Y - V) := by noncomm_ring
  rw [e]
  refine (hsNorm_add_le _ _).trans_eq ?_
  rw [hsNorm_mul_right _ _ hY, hsNorm_mul_left _ _ hU]

theorem map_sub_ratCast (M N : Matrix (Fin n) (Fin n) ℚ) :
    (M - N).map ((↑) : ℚ → ℝ) = M.map (↑) - N.map (↑) := by
  ext i j
  simp

theorem map_mul_ratCast (M N : Matrix (Fin n) (Fin n) ℚ) :
    (M * N).map ((↑) : ℚ → ℝ) = M.map (↑) * N.map (↑) :=
  Matrix.map_mul (f := Rat.castHom ℝ)

theorem map_one_ratCast : (1 : Matrix (Fin n) (Fin n) ℚ).map ((↑) : ℚ → ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem transpose_monomialMatrix {R : Type*} [Zero R] (τ : Equiv.Perm (Fin n)) (c : Fin n → R) :
    (monomialMatrix τ c)ᵀ = monomialMatrix τ⁻¹ fun j => c (τ⁻¹ j) := by
  ext i j
  by_cases h : j = τ i
  · subst h
    simp [monomialMatrix]
  · have h' : i ≠ τ.symm j := fun h' => h (by rw [h']; simp)
    simp [monomialMatrix, h, h']

theorem transpose_mul_monomialMatrix {R : Type*} [CommRing R] (τ : Equiv.Perm (Fin n))
    (c : Fin n → R) (hc : ∀ j, c j * c j = 1) :
    (monomialMatrix τ c)ᵀ * monomialMatrix τ c = 1 := by
  rw [transpose_monomialMatrix, monomialMatrix_mul, inv_mul_cancel, ← monomialMatrix_one]
  congr 1
  funext l
  simp [hc]

theorem sum_sq_sub_monomialMatrix_col {R : Type*} [CommRing R] (τ ρ : Equiv.Perm (Fin n))
    (c d : Fin n → R) (l : Fin n) :
    ∑ i, (monomialMatrix τ c i l - monomialMatrix ρ d i l) ^ 2 =
      if τ l = ρ l then (c l - d l) ^ 2 else c l ^ 2 + d l ^ 2 := by
  by_cases h : τ l = ρ l
  · rw [ite_eq_left h]
    rw [sum_eq_single (τ l) (fun i _ hi => by simp [monomialMatrix, hi, ← h])
      fun hh => absurd (mem_univ _) hh]
    simp [monomialMatrix, h]
  · rw [ite_eq_right h]
    have e : ∀ i, (monomialMatrix τ c i l - monomialMatrix ρ d i l) ^ 2 =
        monomialMatrix τ c i l ^ 2 + monomialMatrix ρ d i l ^ 2 := by
      intro i
      have hprod : monomialMatrix τ c i l * monomialMatrix ρ d i l = 0 := by
        by_cases h1 : i = τ l
        · have h2 : i ≠ ρ l := fun h2 => h (h1.symm.trans h2)
          simp [monomialMatrix, h2]
        · simp [monomialMatrix, h1]
      linear_combination (-2 : R) * hprod
    rw [sum_congr rfl fun i _ => e i, sum_add_distrib,
      sum_eq_single (τ l) (fun i _ hi => by simp [monomialMatrix, hi])
        fun hh => absurd (mem_univ _) hh,
      sum_eq_single (ρ l) (fun i _ hi => by simp [monomialMatrix, hi])
        fun hh => absurd (mem_univ _) hh]
    simp [monomialMatrix]

theorem differingColumns_bounds (τ ρ : Equiv.Perm (Fin n)) (c d : Fin n → ℚ)
    (hc : ∀ j, c j = 1 ∨ c j = -1) (hd : ∀ j, d j = 1 ∨ d j = -1) :
    2 * ((differingColumns (monomialMatrix τ c) (monomialMatrix ρ d)).card : ℚ) ≤
        ∑ i, ∑ j, (monomialMatrix τ c i j - monomialMatrix ρ d i j) ^ 2 ∧
      ∑ i, ∑ j, (monomialMatrix τ c i j - monomialMatrix ρ d i j) ^ 2 ≤
        4 * ((differingColumns (monomialMatrix τ c) (monomialMatrix ρ d)).card : ℚ) := by
  set D := differingColumns (monomialMatrix τ c) (monomialMatrix ρ d) with hD
  have hc0 : ∀ j, c j ≠ 0 := fun j => by rcases hc j with h | h <;> rw [h] <;> norm_num
  have hcsq : ∀ j, c j ^ 2 = 1 := fun j => by rcases hc j with h | h <;> rw [h] <;> norm_num
  have hdsq : ∀ j, d j ^ 2 = 1 := fun j => by rcases hd j with h | h <;> rw [h] <;> norm_num
  rw [sum_comm]
  simp only [sum_sq_sub_monomialMatrix_col]
  have hzero : ∀ j ∉ D, (if τ j = ρ j then (c j - d j) ^ 2 else c j ^ 2 + d j ^ 2) = 0 := by
    intro j hj
    rw [hD, mem_differingColumns_monomialMatrix (hc0 j), not_not] at hj
    rw [ite_eq_left hj.1, hj.2, sub_self]
    norm_num
  have hrange : ∀ j ∈ D, 2 ≤ (if τ j = ρ j then (c j - d j) ^ 2 else c j ^ 2 + d j ^ 2) ∧
      (if τ j = ρ j then (c j - d j) ^ 2 else c j ^ 2 + d j ^ 2) ≤ 4 := by
    intro j hj
    rw [hD, mem_differingColumns_monomialMatrix (hc0 j)] at hj
    by_cases h : τ j = ρ j
    · rw [ite_eq_left h]
      have hne : c j ≠ d j := fun h' => hj ⟨h, h'⟩
      rcases hc j with h1 | h1 <;> rcases hd j with h2 | h2 <;> rw [h1, h2] at hne ⊢ <;>
        norm_num at hne <;> norm_num
    · rw [ite_eq_right h, hcsq, hdsq]
      norm_num
  rw [← sum_subset (subset_univ D) fun j _ hj => hzero j hj]
  constructor
  · calc 2 * (D.card : ℚ) = ∑ _j ∈ D, (2 : ℚ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun j hj => (hrange j hj).1
  · calc _ ≤ ∑ _j ∈ D, (4 : ℚ) := sum_le_sum fun j hj => (hrange j hj).2
      _ = 4 * (D.card : ℚ) := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem hsNorm_map_sq (M : Matrix (Fin n) (Fin n) ℚ) :
    hsNorm (M.map ((↑) : ℚ → ℝ)) ^ 2 = ((∑ i, ∑ j, M i j ^ 2 : ℚ) : ℝ) / n := by
  rw [hsNorm_sq]
  push_cast
  rfl

theorem isMonomial_map_intCast {P : Matrix (Fin n) (Fin n) ℤ} (hP : IsMonomial P) :
    IsMonomial (P.map ((↑) : ℤ → ℚ)) := by
  have e : ∀ i j, (P.map ((↑) : ℤ → ℚ)) i j ≠ 0 ↔ P i j ≠ 0 := fun i j => by simp
  constructor
  · intro i
    obtain ⟨j, hj, hu⟩ := hP.1 i
    exact ⟨j, (e i j).mpr hj, fun j' hj' => hu j' ((e i j').mp hj')⟩
  · intro j
    obtain ⟨i, hi, hu⟩ := hP.2 j
    exact ⟨i, (e i j).mpr hi, fun i' hi' => hu i' ((e i' j).mp hi')⟩

end Norms

theorem isSofic_of_orthogonal_models {G : Type u} [Group G] (c : G → ℝ)
    (hc : ∀ g, g ≠ 1 → 0 < c g)
    (h : ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) ℚ), 0 < n ∧
      (∀ g, A g ∈ Matrix.orthogonalGroup (Fin n) ℚ) ∧
      (∀ g ∈ F, ∀ h ∈ F, hsNorm ((A (g * h) - A g * A h).map ((↑) : ℚ → ℝ)) ≤ ε) ∧
      (∀ g ∈ F, g ≠ 1 → c g ≤ hsNorm ((A g - 1).map ((↑) : ℚ → ℝ))) ∧
      ∀ g ∈ F, Real.log ((latticePreimage (A g)).index : ℝ) ≤ ε * n) : IsSofic G := by
  classical
  refine isSofic_of_models fun F₀ => ?_
  set cs : ℝ := (1 + ∑ g ∈ F₀.erase 1, (c g)⁻¹)⁻¹ with hcs
  have hsum : 0 ≤ ∑ g ∈ F₀.erase 1, (c g)⁻¹ :=
    sum_nonneg fun g hg => inv_nonneg.mpr (hc g (ne_of_mem_erase hg)).le
  have hcs0 : 0 < cs := inv_pos.mpr (by linarith)
  have hcsle : ∀ g ∈ F₀, g ≠ 1 → cs ≤ c g := by
    intro g hg hg1
    have hcg := hc g hg1
    have h1 : (c g)⁻¹ ≤ 1 + ∑ g ∈ F₀.erase 1, (c g)⁻¹ := by
      have := single_le_sum (f := fun g => (c g)⁻¹)
        (fun g' hg' => inv_nonneg.mpr (hc g' (ne_of_mem_erase hg')).le)
        (mem_erase.mpr ⟨hg1, hg⟩)
      linarith
    calc cs = (1 + ∑ g ∈ F₀.erase 1, (c g)⁻¹)⁻¹ := rfl
      _ ≤ ((c g)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hcg) h1
      _ = c g := inv_inv _
  refine ⟨cs ^ 2 / 16, by positivity, fun α hα => ?_⟩
  set b₀ : ℝ := min (min (cs / 2) (α / 8)) 1 with hb₀
  have hb₀0 : 0 < b₀ := lt_min (lt_min (by positivity) (by positivity)) one_pos
  have hb₀1 : b₀ ≤ 1 := min_le_right _ _
  have hb₀cs : b₀ ≤ cs / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hb₀α : b₀ ≤ α / 8 := (min_le_left _ _).trans (min_le_right _ _)
  set r : ℝ := (b₀ / 2) ^ 2 / (128 * π ^ 2) with hr
  have hr0 : 0 < r := by positivity
  set ε : ℝ := min (b₀ / 2) (2 * r ^ 4) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hεb : ε ≤ b₀ / 2 := min_le_left _ _
  have hεr : ε ≤ 2 * r ^ 4 := min_le_right _ _
  have hδ : 128 * π ^ 2 * (ε / 2) ^ ((1 : ℝ) / 4) ≤ (b₀ / 2) ^ 2 := by
    have h1 : (ε / 2) ^ ((1 : ℝ) / 4) ≤ (r ^ 4) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h2 : (r ^ 4) ^ ((1 : ℝ) / 4) = r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]
      norm_num
    rw [h2] at h1
    have h3 : 128 * π ^ 2 * r = (b₀ / 2) ^ 2 := by
      rw [hr]
      field_simp
    have h4 : (0 : ℝ) ≤ 128 * π ^ 2 := by positivity
    nlinarith
  set F' : Finset G := F₀ ∪ F₀.biUnion (fun g => F₀.image fun h => g * h) ∪ {1} with hF'
  have h1F : (1 : G) ∈ F' := by simp [hF']
  have hF₀F : ∀ g ∈ F₀, g ∈ F' := fun g hg => by simp [hF', hg]
  have hmulF : ∀ g ∈ F₀, ∀ h ∈ F₀, g * h ∈ F' := fun g hg h hh =>
    mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨g, hg, mem_image.mpr ⟨h, hh, rfl⟩⟩))
  obtain ⟨n, A, hn, hAo, hdef, hsep, hlog⟩ := h F' ε hε0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set Ar : G → Matrix (Fin n) (Fin n) ℝ := fun x => (A x).map ((↑) : ℚ → ℝ) with hAr
  have hAro : ∀ x, (Ar x)ᵀ * Ar x = 1 := fun x => transpose_mul_self_map_of_mem (hAo x)
  have hAro' : ∀ x, Ar x * (Ar x)ᵀ = 1 := fun x => mul_eq_one_comm.mp (hAro x)
  have hdefR : ∀ g ∈ F', ∀ h ∈ F', hsNorm (Ar (g * h) - Ar g * Ar h) ≤ ε := by
    intro g hg h hh
    have := hdef g hg h hh
    rwa [map_sub_ratCast, map_mul_ratCast] at this
  have hA1 : hsNorm (Ar 1 - 1) ≤ ε := by
    have h1 := hdefR 1 h1F 1 h1F
    rw [mul_one, hsNorm_sub_comm] at h1
    have e : Ar 1 * Ar 1 - Ar 1 = Ar 1 * (Ar 1 - 1) := by noncomm_ring
    rw [e, hsNorm_mul_left _ _ (hAro 1)] at h1
    exact h1
  have hO : ∀ x : G, ∃ P : Matrix (Fin n) (Fin n) ℚ, IsMonomial P ∧
      (∀ i j, P i j = 0 ∨ P i j = 1 ∨ P i j = -1) ∧ (x = 1 → P = 1) ∧
      (x ∈ F' → hsNorm (Ar x - P.map ((↑) : ℚ → ℝ)) ≤ b₀) := by
    intro x
    by_cases hx1 : x = 1
    · refine ⟨1, isMonomial_one, fun i j => ?_, fun _ => rfl, fun _ => ?_⟩
      · rw [Matrix.one_apply]
        split_ifs <;> simp
      · rw [hx1, map_one_ratCast]
        linarith
    · by_cases hxF : x ∈ F'
      · obtain ⟨Pz, hPm, hPe, hPn⟩ := orthogonal_near_signed_perm n (A x) hn (hAo x)
        refine ⟨Pz.map ((↑) : ℤ → ℚ), isMonomial_map_intCast hPm, fun i j => ?_,
          fun h => absurd h hx1, fun _ => ?_⟩
        · rcases hPe i j with h | h | h <;> simp [h]
        · have e : (Pz.map ((↑) : ℤ → ℚ)).map ((↑) : ℚ → ℝ) = Pz.map ((↑) : ℤ → ℝ) := by
            ext i j
            simp
          rw [e]
          have hl : Real.log ((latticePreimage (A x)).index : ℝ) / (2 * n) ≤ ε / 2 := by
            rw [div_le_iff₀ (by positivity)]
            have := hlog x hxF
            linarith
          have hl0 : 0 ≤ Real.log ((latticePreimage (A x)).index : ℝ) / (2 * n) := by
            have := latticePreimage_finiteIndex (A x)
            have hι : 1 ≤ (latticePreimage (A x)).index :=
              Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
            have : 0 ≤ Real.log ((latticePreimage (A x)).index : ℝ) :=
              Real.log_nonneg (by exact_mod_cast hι)
            positivity
          have hrp := Real.rpow_le_rpow hl0 hl (by norm_num : (0 : ℝ) ≤ 1 / 4)
          have hsq : hsNorm (Ar x - Pz.map ((↑) : ℤ → ℝ)) ^ 2 ≤ (b₀ / 2) ^ 2 := by
            refine hPn.trans (le_trans ?_ hδ)
            exact mul_le_mul_of_nonneg_left hrp (by positivity)
          have := abs_le_of_sq_le_sq' hsq (by positivity)
          linarith [this.2]
      · exact ⟨1, isMonomial_one, fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp,
          fun h => absurd h hx1, fun h => absurd h hxF⟩
  choose P hPm hPe hP1 hPb using hO
  have hform := fun x => exists_monomialMatrix (hPm x)
  choose τ cw hcw hPeq using hform
  obtain ⟨hτ1, hc1⟩ := monomialMatrix_eq_one_iff (hcw 1) ((hPeq 1).symm.trans (hP1 1 rfl))
  have hcw1 : ∀ x j, cw x j = 1 ∨ cw x j = -1 := by
    intro x j
    have h1 : P x (τ x j) j = cw x j := by
      rw [hPeq x]
      simp [monomialMatrix]
    rcases hPe x (τ x j) j with h | h | h
    · exact absurd (h1.symm.trans h) (hcw x j)
    · exact Or.inl (h1.symm.trans h)
    · exact Or.inr (h1.symm.trans h)
  set Pr : G → Matrix (Fin n) (Fin n) ℝ := fun x => (P x).map ((↑) : ℚ → ℝ) with hPr
  have hPro : ∀ x, (Pr x)ᵀ * Pr x = 1 := by
    intro x
    simp only [hPr]
    have e : (monomialMatrix (τ x) (cw x)).map ((↑) : ℚ → ℝ) =
        monomialMatrix (τ x) fun j => (cw x j : ℝ) := by
      ext i j
      by_cases h : i = τ x j <;> simp [monomialMatrix, h]
    rw [hPeq x, e]
    refine transpose_mul_monomialMatrix _ _ fun j => ?_
    rcases hcw1 x j with h | h <;> simp [h]
  have hPro' : ∀ x, Pr x * (Pr x)ᵀ = 1 := fun x => mul_eq_one_comm.mp (hPro x)
  have hPb' : ∀ x ∈ F', hsNorm (Ar x - Pr x) ≤ b₀ := fun x hx => hPb x hx
  obtain ⟨X, _, _, φ, hX, hφ1, hdefφ, hsepφ⟩ := exists_perm_model hn F₀ τ cw hcw hτ1 hc1
  have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast hX
  refine ⟨X, inferInstance, inferInstance, φ, hX, hφ1, fun g hg h hh => ?_,
    fun g hg hg1 => ?_⟩
  · refine (hdefφ g hg h hh).trans ?_
    have hgF := hF₀F g hg
    have hhF := hF₀F h hh
    have hghF := hmulF g hg h hh
    have hprod := monomialMatrix_mul (τ g) (τ h) (cw g) (cw h)
    have hb := (differingColumns_bounds (τ (g * h)) (τ g * τ h) (cw (g * h))
      (fun l => cw g (τ h l) * cw h l) (hcw1 _) fun l => by
        rcases hcw1 g (τ h l) with h1 | h1 <;> rcases hcw1 h l with h2 | h2 <;>
          simp [h1, h2]).1
    rw [← hprod, ← hPeq (g * h), ← hPeq g, ← hPeq h] at hb
    rw [← hPeq (g * h), ← hPeq g, ← hPeq h]
    have hnorm : hsNorm (Pr (g * h) - Pr g * Pr h) ≤ 4 * b₀ := by
      have h1 := hsNorm_sub_le_sub_add (Pr (g * h)) (Ar (g * h)) (Pr g * Pr h)
      have h2 := hsNorm_sub_le_sub_add (Ar (g * h)) (Ar g * Ar h) (Pr g * Pr h)
      have h3 := hsNorm_mul_sub_mul_le (Ar g) (Ar h) (Pr g) (Pr h) (hAro' h) (hPro g)
      have h4 := hPb' (g * h) hghF
      rw [hsNorm_sub_comm] at h4
      have h5 := hdefR g hgF h hhF
      have h6 := hPb' g hgF
      have h7 := hPb' h hhF
      linarith
    have hsq : hsNorm (Pr (g * h) - Pr g * Pr h) ^ 2 ≤ 16 * b₀ := by
      have h0 := hsNorm_nonneg (Pr (g * h) - Pr g * Pr h)
      nlinarith
    have heq : Pr (g * h) - Pr g * Pr h = (P (g * h) - P g * P h).map ((↑) : ℚ → ℝ) := by
      rw [map_sub_ratCast, map_mul_ratCast]
    rw [heq, hsNorm_map_sq] at hsq
    have hbR : 2 * ((differingColumns (P (g * h)) (P g * P h)).card : ℝ) ≤
        ((∑ i, ∑ j, (P (g * h) - P g * P h) i j ^ 2 : ℚ) : ℝ) := by
      have : (2 * ((differingColumns (P (g * h)) (P g * P h)).card : ℚ) : ℝ) ≤
          ((∑ i, ∑ j, (P (g * h) - P g * P h) i j ^ 2 : ℚ) : ℝ) := by
        exact_mod_cast hb
      exact_mod_cast this
    rw [div_le_iff₀ hn'] at hsq
    have h8 := mul_le_mul_of_nonneg_right hb₀α hn'.le
    have hD : ((differingColumns (P (g * h)) (P g * P h)).card : ℝ) ≤ α * n := by linarith
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hn').mpr hD) hXpos.le
  · refine le_trans ?_ (hsepφ g hg)
    rw [← hPeq g]
    have hgF := hF₀F g hg
    have hb := (differingColumns_bounds (τ g) 1 (cw g) (fun _ => 1) (hcw1 g)
      fun _ => Or.inl rfl).2
    rw [monomialMatrix_one, ← hPeq g] at hb
    have hlow : cs / 2 ≤ hsNorm (Pr g - 1) := by
      have h1 := hsNorm_sub_le_sub_add (Ar g) (Pr g) 1
      have h2 := hsep g hgF hg1
      rw [map_sub_ratCast, map_one_ratCast] at h2
      have h3 := hPb' g hgF
      have h4 := hcsle g hg hg1
      linarith
    have hsq : cs ^ 2 / 4 ≤ hsNorm (Pr g - 1) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlow 2
      linarith
    have heq : Pr g - 1 = (P g - 1).map ((↑) : ℚ → ℝ) := by
      rw [map_sub_ratCast, map_one_ratCast]
    rw [heq, hsNorm_map_sq, le_div_iff₀ hn'] at hsq
    have hbR : ((∑ i, ∑ j, (P g - 1) i j ^ 2 : ℚ) : ℝ) ≤
        4 * ((differingColumns (P g) 1).card : ℝ) := by
      have : (((∑ i, ∑ j, (P g - 1) i j ^ 2 : ℚ)) : ℝ) ≤
          ((4 * ((differingColumns (P g) 1).card : ℚ) : ℚ) : ℝ) := by
        exact_mod_cast hb
      exact_mod_cast this
    have hD : cs ^ 2 / 16 * n ≤ ((differingColumns (P g) 1).card : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hn').mpr hD) hXpos.le

end B0092
