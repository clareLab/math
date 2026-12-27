module

public import B0098.Matrix.Kraus

@[expose] public section

namespace B0098

open Matrix Statements
open scoped ComplexOrder MatrixOrder

section Contraction

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem posSemidef_one_sub_mul_conjTranspose_of_contraction {V : Matrix κ ι ℂ}
    (hV : (1 - Vᴴ * V).PosSemidef) : (1 - V * Vᴴ).PosSemidef := by
  have hB := posSemidef_self_mul_conjTranspose V
  have h2 : (V * Vᴴ - V * Vᴴ * (V * Vᴴ)).PosSemidef := by
    have h := hV.mul_mul_conjTranspose_same V
    convert h using 1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have e1 : V * Vᴴ - V * Vᴴ * (V * Vᴴ) = hB.1.cfc (fun x => x - x * x) := by
    rw [cfc_sub, ← cfc_mul_cfc, cfc_id_eq]
  rw [e1] at h2
  have e2 : (1 : Matrix κ κ ℂ) - V * Vᴴ = hB.1.cfc (fun x => 1 - x) := by
    rw [cfc_sub, cfc_const_one, cfc_id_eq]
  rw [e2]
  exact posSemidef_cfc hB.1 fun k => by
    nlinarith [hB.eigenvalues_nonneg k, nonneg_of_posSemidef_cfc hB.1 h2 k]

theorem lamMax_conj_le {V : Matrix κ ι ℂ} (hV : (1 - Vᴴ * V).PosSemidef) {ω : Matrix ι ι ℂ}
    (hω : ω.PosSemidef) : lamMax (V * ω * Vᴴ) ≤ lamMax ω := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · rw [lamMax_of_isEmpty]
    exact lamMax_nonneg hω
  have hc := lamMax_nonneg hω
  have h1 : (lamMax ω • (1 : Matrix ι ι ℂ) - ω).PosSemidef := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · have e : lamMax ω • (1 : Matrix ι ι ℂ) - ω = 0 := by
        ext i
        exact isEmptyElim i
      rw [e]
      exact PosSemidef.zero
    · exact (lamMax_le_iff hω.1 _).mp le_rfl
  have h2 := posSemidef_one_sub_mul_conjTranspose_of_contraction hV
  refine (lamMax_le_iff (hω.mul_mul_conjTranspose_same V).1 _).mpr ?_
  have e : lamMax ω • (1 : Matrix κ κ ℂ) - V * ω * Vᴴ =
      V * (lamMax ω • 1 - ω) * Vᴴ + lamMax ω • (1 - V * Vᴴ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, smul_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one]
    abel
  rw [e]
  exact (h1.mul_mul_conjTranspose_same V).add (h2.smul hc)

omit [Fintype ι] [DecidableEq κ] in
theorem posSemidef_one_sub_sum_unit {V : Matrix κ ι ℂ} (hV : (1 - Vᴴ * V).PosSemidef) :
    (1 - ∑ _m : Unit, Vᴴ * V).PosSemidef := by
  rwa [Fintype.sum_unique]

theorem minEntropy_le_of_lamMax_le {M : Matrix ι ι ℂ} {N : Matrix κ κ ℂ} (hM : M.PosSemidef)
    (h : lamMax N ≤ lamMax M) : minEntropy M ≤ minEntropy N := by
  unfold minEntropy
  exact (entropy_value_le_iff (lamMax_nonneg hM)).mpr h

theorem smoothMinEntropy_le_conj {V : Matrix κ ι ℂ} (hV : (1 - Vᴴ * V).PosSemidef)
    {ω : Matrix ι ι ℂ} (hω : Subnormalised ω) (ε : ℝ) :
    smoothMinEntropy ε ω ≤ smoothMinEntropy ε (V * ω * Vᴴ) := by
  have hK := posSemidef_one_sub_sum_unit hV
  unfold smoothMinEntropy
  refine iSup₂_le fun τ hτ => le_iSup₂_of_le (V * τ * Vᴴ) ⟨?_, ?_⟩ ?_
  · have h := subnormalised_kraus (K := fun _ : Unit => V) hK hτ.1
    simpa only [Fintype.sum_unique] using h
  · have h := (kraus_monotonicity ι κ Unit (fun _ => V) hK ω τ hω hτ.1).2.2
    simp only [Fintype.sum_unique] at h
    exact h.trans hτ.2
  · exact minEntropy_le_of_lamMax_le hτ.1.1 (lamMax_conj_le hV hτ.1.1)

theorem smoothMinEntropyTrace_le_conj {V : Matrix κ ι ℂ} (hV : (1 - Vᴴ * V).PosSemidef)
    {ω : Matrix ι ι ℂ} (hω : Subnormalised ω) (ε : ℝ) :
    smoothMinEntropyTrace ε ω ≤ smoothMinEntropyTrace ε (V * ω * Vᴴ) := by
  have hK := posSemidef_one_sub_sum_unit hV
  unfold smoothMinEntropyTrace
  refine iSup₂_le fun τ hτ => le_iSup₂_of_le (V * τ * Vᴴ) ⟨?_, ?_⟩ ?_
  · have h := subnormalised_kraus (K := fun _ : Unit => V) hK hτ.1
    simpa only [Fintype.sum_unique] using h
  · have h := (kraus_monotonicity ι κ Unit (fun _ => V) hK ω τ hω hτ.1).1
    simp only [Fintype.sum_unique] at h
    exact h.trans hτ.2
  · exact minEntropy_le_of_lamMax_le hτ.1.1 (lamMax_conj_le hV hτ.1.1)

omit [DecidableEq κ] in
theorem exists_contraction_mul_mul (A : Matrix ι κ ℂ) :
    ∃ V : Matrix κ ι ℂ, (1 - Vᴴ * V).PosSemidef ∧ V * (A * Aᴴ) * Vᴴ = Aᴴ * A := by
  have hR := posSemidef_self_mul_conjTranspose A
  obtain ⟨h1, h2⟩ := factor_through_sqrt hR (C := A) rfl
  generalize hR.1.cfc pseudoInverseSqrt * A = W at h1 h2
  refine ⟨Wᴴ, by rwa [conjTranspose_conjTranspose], ?_⟩
  have h1' : Wᴴ * hR.1.cfc Real.sqrt = Aᴴ := by
    have e := congrArg conjTranspose h1
    rwa [conjTranspose_mul, conjTranspose_cfc] at e
  calc Wᴴ * (A * Aᴴ) * Wᴴᴴ = Wᴴ * (hR.1.cfc Real.sqrt * hR.1.cfc Real.sqrt) * W := by
        rw [cfc_sqrt_mul_self hR, conjTranspose_conjTranspose]
    _ = (Wᴴ * hR.1.cfc Real.sqrt) * (hR.1.cfc Real.sqrt * W) := by simp only [Matrix.mul_assoc]
    _ = Aᴴ * A := by rw [h1', h1]

theorem lamMax_mul_conjTranspose_le (A : Matrix ι κ ℂ) :
    lamMax (Aᴴ * A) ≤ lamMax (A * Aᴴ) := by
  obtain ⟨V, hV, hVA⟩ := exists_contraction_mul_mul A
  rw [← hVA]
  exact lamMax_conj_le hV (posSemidef_self_mul_conjTranspose A)

theorem lamMax_mul_conjTranspose_comm (A : Matrix ι κ ℂ) :
    lamMax (A * Aᴴ) = lamMax (Aᴴ * A) := by
  refine le_antisymm ?_ (lamMax_mul_conjTranspose_le A)
  have h := lamMax_mul_conjTranspose_le Aᴴ
  rwa [conjTranspose_conjTranspose] at h

omit [DecidableEq ι] [DecidableEq κ] in
theorem subnormalised_conjTranspose_mul {A : Matrix ι κ ℂ} (hA : Subnormalised (A * Aᴴ)) :
    Subnormalised (Aᴴ * A) :=
  ⟨posSemidef_conjTranspose_mul_self A, by rw [trace_mul_comm]; exact hA.2⟩

theorem smoothMinEntropy_mul_conjTranspose_comm {A : Matrix ι κ ℂ}
    (hA : Subnormalised (A * Aᴴ)) (ε : ℝ) :
    smoothMinEntropy ε (A * Aᴴ) = smoothMinEntropy ε (Aᴴ * A) := by
  obtain ⟨V, hV, hVA⟩ := exists_contraction_mul_mul A
  obtain ⟨W, hW, hWA⟩ := exists_contraction_mul_mul Aᴴ
  rw [conjTranspose_conjTranspose] at hWA
  refine le_antisymm ?_ ?_
  · rw [← hVA]
    exact smoothMinEntropy_le_conj hV hA ε
  · rw [← hWA]
    exact smoothMinEntropy_le_conj hW (subnormalised_conjTranspose_mul hA) ε

theorem smoothMinEntropyTrace_mul_conjTranspose_comm {A : Matrix ι κ ℂ}
    (hA : Subnormalised (A * Aᴴ)) (ε : ℝ) :
    smoothMinEntropyTrace ε (A * Aᴴ) = smoothMinEntropyTrace ε (Aᴴ * A) := by
  obtain ⟨V, hV, hVA⟩ := exists_contraction_mul_mul A
  obtain ⟨W, hW, hWA⟩ := exists_contraction_mul_mul Aᴴ
  rw [conjTranspose_conjTranspose] at hWA
  refine le_antisymm ?_ ?_
  · rw [← hVA]
    exact smoothMinEntropyTrace_le_conj hV hA ε
  · rw [← hWA]
    exact smoothMinEntropyTrace_le_conj hW (subnormalised_conjTranspose_mul hA) ε

end Contraction

section Conjugate

variable {ι m n : Type}

theorem map_conj_map_conj {p q : Type} (M : Matrix p q ℂ) :
    (M.map (starRingEnd ℂ)).map (starRingEnd ℂ) = M := by
  ext i j
  simp

theorem map_conj_mul [Fintype n] (M : Matrix m n ℂ) (N : Matrix n m ℂ) :
    (M * N).map (starRingEnd ℂ) = M.map (starRingEnd ℂ) * N.map (starRingEnd ℂ) :=
  Matrix.map_mul

theorem conjTranspose_map_conj {p q : Type} (M : Matrix p q ℂ) :
    (M.map (starRingEnd ℂ))ᴴ = Mᴴ.map (starRingEnd ℂ) := by
  ext i j
  simp [conjTranspose_apply]

theorem trace_map_conj [Fintype ι] (M : Matrix ι ι ℂ) :
    (M.map (starRingEnd ℂ)).trace = starRingEnd ℂ M.trace := by
  simp [Matrix.trace]

theorem re_trace_map_conj [Fintype ι] (M : Matrix ι ι ℂ) :
    (M.map (starRingEnd ℂ)).trace.re = M.trace.re := by
  rw [trace_map_conj, Complex.conj_re]

theorem posSemidef_map_conj [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    (M.map (starRingEnd ℂ)).PosSemidef := by
  have h := cfc_sqrt_mul_conjTranspose hM
  rw [← h, map_conj_mul, ← conjTranspose_map_conj]
  exact posSemidef_self_mul_conjTranspose _

theorem isHermitian_map_conj {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (M.map (starRingEnd ℂ)).IsHermitian := by
  rw [IsHermitian, conjTranspose_map_conj, hM.eq]

theorem cfc_map_conj [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hB : (A.map (starRingEnd ℂ)).IsHermitian) (f : ℝ → ℝ) :
    hB.cfc f = (hA.cfc f).map (starRingEnd ℂ) := by
  obtain ⟨p, hp⟩ := exists_polynomial_eval_eq
    (Finset.univ.image hA.eigenvalues ∪ Finset.univ.image hB.eigenvalues) f
  rw [cfc_eq_aeval _ hA (fun k => by simp) hp, cfc_eq_aeval _ hB (fun k => by simp) hp]
  have hΦ : ∀ M : Matrix ι ι ℂ,
      M.map (starRingEnd ℂ) = Complex.conjAe.toAlgHom.mapMatrix M := fun M => by
    ext i j
    simp
  rw [hΦ, hΦ, Polynomial.aeval_algHom_apply]

theorem sqrt_map_conj [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    CFC.sqrt (M.map (starRingEnd ℂ)) = (CFC.sqrt M).map (starRingEnd ℂ) := by
  rw [sqrt_eq_cfc (posSemidef_map_conj hM), sqrt_eq_cfc hM]
  exact cfc_map_conj hM.1 _ Real.sqrt

theorem traceNorm_map_conj [Fintype m] [Fintype n] [DecidableEq n] (Z : Matrix m n ℂ) :
    traceNorm (Z.map (starRingEnd ℂ)) = traceNorm Z := by
  unfold traceNorm
  rw [conjTranspose_map_conj, ← map_conj_mul, sqrt_map_conj (posSemidef_conjTranspose_mul_self Z),
    re_trace_map_conj]

theorem fidelity_map_conj [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    fidelity (ρ.map (starRingEnd ℂ)) (σ.map (starRingEnd ℂ)) = fidelity ρ σ := by
  unfold fidelity
  rw [sqrt_map_conj hρ, sqrt_map_conj hσ, ← map_conj_mul, traceNorm_map_conj, re_trace_map_conj,
    re_trace_map_conj]

theorem purifiedDistance_map_conj [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    purifiedDistance (ρ.map (starRingEnd ℂ)) (σ.map (starRingEnd ℂ)) = purifiedDistance ρ σ := by
  unfold purifiedDistance
  rw [fidelity_map_conj hρ hσ]

theorem traceDistance_map_conj [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) :
    traceDistance (ρ.map (starRingEnd ℂ)) (σ.map (starRingEnd ℂ)) = traceDistance ρ σ := by
  unfold traceDistance
  rw [← Matrix.map_sub _ (map_sub (starRingEnd ℂ)), traceNorm_map_conj, re_trace_map_conj,
    re_trace_map_conj]

theorem smul_one_sub_map_conj [DecidableEq ι] (l : ℝ) (M : Matrix ι ι ℂ) :
    (l • (1 : Matrix ι ι ℂ) - M).map (starRingEnd ℂ) = l • 1 - M.map (starRingEnd ℂ) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp [Matrix.one_apply_ne h]

theorem lamMax_map_conj [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    lamMax (M.map (starRingEnd ℂ)) = lamMax M := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [lamMax_of_isEmpty, lamMax_of_isEmpty]
  have hM' := isHermitian_map_conj hM
  refine le_antisymm ((lamMax_le_iff hM' _).mpr ?_) ((lamMax_le_iff hM _).mpr ?_)
  · rw [← smul_one_sub_map_conj]
    exact posSemidef_map_conj ((lamMax_le_iff hM _).mp le_rfl)
  · have h := posSemidef_map_conj ((lamMax_le_iff hM' (lamMax (M.map (starRingEnd ℂ)))).mp le_rfl)
    rwa [← smul_one_sub_map_conj, map_conj_map_conj] at h

theorem minEntropy_map_conj [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    minEntropy (M.map (starRingEnd ℂ)) = minEntropy M := by
  unfold minEntropy
  rw [lamMax_map_conj hM]

theorem subnormalised_map_conj [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : Subnormalised M) :
    Subnormalised (M.map (starRingEnd ℂ)) :=
  ⟨posSemidef_map_conj hM.1, by rw [re_trace_map_conj]; exact hM.2⟩

theorem smoothMinEntropy_le_map_conj [Fintype ι] [DecidableEq ι]
    {ω : Matrix ι ι ℂ} (hω : ω.PosSemidef) (ε : ℝ) :
    smoothMinEntropy ε ω ≤ smoothMinEntropy ε (ω.map (starRingEnd ℂ)) := by
  unfold smoothMinEntropy
  refine iSup₂_le fun τ hτ => le_iSup₂_of_le (τ.map (starRingEnd ℂ))
    ⟨subnormalised_map_conj hτ.1, ?_⟩ ?_
  · rw [purifiedDistance_map_conj hω hτ.1.1]
    exact hτ.2
  · rw [minEntropy_map_conj hτ.1.1.1]

theorem smoothMinEntropy_map_conj [Fintype ι] [DecidableEq ι]
    {ω : Matrix ι ι ℂ} (hω : ω.PosSemidef) (ε : ℝ) :
    smoothMinEntropy ε (ω.map (starRingEnd ℂ)) = smoothMinEntropy ε ω := by
  refine le_antisymm ?_ (smoothMinEntropy_le_map_conj hω ε)
  have h := smoothMinEntropy_le_map_conj (posSemidef_map_conj hω) ε
  rwa [map_conj_map_conj] at h

theorem smoothMinEntropyTrace_le_map_conj [Fintype ι] [DecidableEq ι]
    (ω : Matrix ι ι ℂ) (ε : ℝ) :
    smoothMinEntropyTrace ε ω ≤ smoothMinEntropyTrace ε (ω.map (starRingEnd ℂ)) := by
  unfold smoothMinEntropyTrace
  refine iSup₂_le fun τ hτ => le_iSup₂_of_le (τ.map (starRingEnd ℂ))
    ⟨subnormalised_map_conj hτ.1, ?_⟩ ?_
  · rw [traceDistance_map_conj]
    exact hτ.2
  · rw [minEntropy_map_conj hτ.1.1.1]

theorem smoothMinEntropyTrace_map_conj [Fintype ι] [DecidableEq ι]
    (ω : Matrix ι ι ℂ) (ε : ℝ) :
    smoothMinEntropyTrace ε (ω.map (starRingEnd ℂ)) = smoothMinEntropyTrace ε ω := by
  refine le_antisymm ?_ (smoothMinEntropyTrace_le_map_conj ω ε)
  have h := smoothMinEntropyTrace_le_map_conj (ω.map (starRingEnd ℂ)) ε
  rwa [map_conj_map_conj] at h

end Conjugate

end B0098
