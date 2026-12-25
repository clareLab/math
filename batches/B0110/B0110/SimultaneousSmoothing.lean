module

public import B0110.OneShot
public import B0110.ExplicitState

@[expose] public section

namespace B0110

open Matrix B0042 B0042.Statements Statements Filter Topology
open scoped ComplexOrder

noncomputable section

section Invariance

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem matrixSqrt_submatrix (A : Matrix V V ℂ) (e : W ≃ V) :
    matrixSqrt (A.submatrix e e) = (matrixSqrt A).submatrix e e :=
  matrixFunction_submatrix _ A e

theorem traceNorm_submatrix (A : Matrix V V ℂ) (e : W ≃ V) :
    traceNorm (A.submatrix e e) = traceNorm A := by
  unfold traceNorm
  rw [conjTranspose_submatrix, submatrix_mul_equiv, matrixSqrt_submatrix, trace_submatrix_equiv']

theorem purifiedDistance_submatrix (τ ω : Matrix V V ℂ) (e : W ≃ V) :
    purifiedDistance (τ.submatrix e e) (ω.submatrix e e) = purifiedDistance τ ω := by
  unfold purifiedDistance generalizedFidelity
  rw [matrixSqrt_submatrix, matrixSqrt_submatrix, submatrix_mul_equiv, traceNorm_submatrix,
    trace_submatrix_equiv', trace_submatrix_equiv']

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem posSemidef_submatrix_iff {A : Matrix V V ℂ} (e : W ≃ V) :
    (A.submatrix e e).PosSemidef ↔ A.PosSemidef := by
  refine ⟨fun h => ?_, fun h => h.submatrix e⟩
  have h2 := h.submatrix e.symm
  rw [submatrix_submatrix, e.self_comp_symm, submatrix_id_id] at h2
  exact h2

theorem minEntropyGE_submatrix_iff {A : Matrix V V ℂ} (e : W ≃ V) (h : ℝ) :
    MinEntropyGE (A.submatrix e e) h ↔ MinEntropyGE A h := by
  unfold MinEntropyGE
  have h1 : Real.exp (-h) • (1 : Matrix W W ℂ) - A.submatrix e e =
      (Real.exp (-h) • (1 : Matrix V V ℂ) - A).submatrix e e := by
    rw [← submatrix_one_equiv e]
    rfl
  rw [h1, posSemidef_submatrix_iff]

omit [DecidableEq V] [DecidableEq W] in
theorem isSubnormalized_submatrix_iff {A : Matrix V V ℂ} (e : W ≃ V) :
    IsSubnormalized (A.submatrix e e) ↔ IsSubnormalized A := by
  unfold IsSubnormalized
  rw [posSemidef_submatrix_iff, trace_submatrix_equiv']

end Invariance

section Copies

def copiesEquiv {ι : Type} (D : ι → ℕ) (n : ℕ) :
    ((i : ι) → Fin (D i ^ n)) ≃ (Fin n → (i : ι) → Fin (D i)) :=
  (Equiv.piCongrRight fun i => (finFunctionFinEquiv (m := D i) (n := n)).symm).trans
    (Equiv.piComm fun (i : ι) (_ : Fin n) => Fin (D i))

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (n : ℕ)

omit [Fintype κ] in
theorem copiesEquiv_join (S : Finset κ) (u : IdxIn (fun i => d i ^ n) S)
    (v : IdxOut (fun i => d i ^ n) S) :
    copiesEquiv d n (join S u v) = fun k => join S
      (copiesEquiv (fun i : {i // i ∈ S} => d i.1) n u k)
      (copiesEquiv (fun i : {i // i ∉ S} => d i.1) n v k) := by
  funext k i
  by_cases h : i ∈ S
  · change finFunctionFinEquiv.symm (Statements.join S u v i) k = Statements.join S _ _ i
    simp only [Statements.join, dite_eq_left h]
    rfl
  · change finFunctionFinEquiv.symm (Statements.join S u v i) k = Statements.join S _ _ i
    simp only [Statements.join, dite_eq_right h]
    rfl

theorem reducedMatrix_submatrix_copiesEquiv (S : Finset κ)
    (A : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ) :
    reducedMatrix (d := fun i => d i ^ n) S (A.submatrix (copiesEquiv d n) (copiesEquiv d n)) =
      (marginal S A).submatrix (copiesEquiv (fun i : {i // i ∈ S} => d i.1) n)
        (copiesEquiv (fun i : {i // i ∈ S} => d i.1) n) := by
  ext u u'
  simp only [reducedMatrix, submatrix_apply, marginal, copiesEquiv_join]
  exact Equiv.sum_comp (copiesEquiv (fun i : {i // i ∉ S} => d i.1) n)
    (fun v => A (fun k => join S (copiesEquiv (fun i : {i // i ∈ S} => d i.1) n u k) (v k))
      (fun k => join S (copiesEquiv (fun i : {i // i ∈ S} => d i.1) n u' k) (v k)))

theorem isSubnormalized_marginal (S : Finset κ) {σ : Matrix (Fin n → Idx d) (Fin n → Idx d) ℂ}
    (hσ : IsSubnormalized σ) : IsSubnormalized (marginal S σ) := by
  refine ⟨?_, ?_⟩
  · rw [marginal_eq]
    exact B0031.margOf_posSemidef _ hσ.1
  · rw [trace_marginal]
    exact hσ.2

end Copies

section Rates

variable {κ : Type} [Fintype κ] [DecidableEq κ] {d : κ → ℕ}

theorem gap_pos_and_decayRate_pos {ρ : Matrix (Idx d) (Idx d) ℂ} (hρ : IsDensityMatrix ρ)
    {X Y : Finset κ} {K L : ℝ} (hK : 0 < K)
    (hKρ : ∀ j k, eigenvalues (reducedMatrix X ρ) j ≠ 0 → eigenvalues (reducedMatrix X ρ) k ≠ 0 →
      Real.log (eigenvalues (reducedMatrix X ρ) j) -
        Real.log (eigenvalues (reducedMatrix X ρ) k) ≤ K)
    (hLρ : ∀ j, eigenvalues (reducedMatrix Y ρ) j ≠ 0 →
      -Real.log (eigenvalues (reducedMatrix Y ρ) j) ≤ L)
    (hJ : (mixedModularCommutator X Y ρ).re ≠ 0) :
    0 < gap K (t0 K L (mixedModularCommutator X Y ρ).re (Fintype.card (IdxIn d X))
        (Fintype.card (IdxIn d Y)))
      (Delta K L (mixedModularCommutator X Y ρ).re (Fintype.card (IdxIn d X))
        (Fintype.card (IdxIn d Y))) (Fintype.card (IdxIn d Y)) ∧
    0 < decayRate K (t0 K L (mixedModularCommutator X Y ρ).re (Fintype.card (IdxIn d X))
        (Fintype.card (IdxIn d Y)))
      (Delta K L (mixedModularCommutator X Y ρ).re (Fintype.card (IdxIn d X))
        (Fintype.card (IdxIn d Y))) (Fintype.card (IdxIn d Y)) := by
  have hρ1 := hρ.1
  have hψ := unit_referenceVector hρ
  have hKψ := logRatio_referenceVector hρ1 X hKρ
  have hLψ := logBound_referenceVector hρ1 Y hLρ
  have hJψ : (modularCommutator (liftParties X) (liftParties Y)
      (referenceVector (matrixSqrt ρ))).re ≠ 0 := by
    rw [modularCommutator_referenceVector X Y hρ1]
    exact hJ
  obtain ⟨ht₀, hΔ, -⟩ :=
    entropy_drop_of_commutator (liftParties X) (liftParties Y) hψ hK hKψ hLψ hJψ
  rw [modularCommutator_referenceVector X Y hρ1, card_liftParties, card_liftParties] at ht₀ hΔ
  have hDpos : 0 < Fintype.card (IdxIn d Y) := by
    have h := card_pos_of_unit (idxEquiv (liftParties Y)) hψ
    rwa [card_liftParties] at h
  have hγ := gamma_pos hK ht₀ hΔ hDpos
  have hτ := tau_pos hK ht₀ hΔ hDpos
  refine ⟨half_pos hγ, ?_⟩
  unfold decayRate radius
  positivity

end Rates

section NotLaminar

theorem eventually_exp_neg_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(n * a)) < b := by
  have h : Tendsto (fun n : ℕ => Real.exp (-(n * a))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const ha)
  exact h.eventually (Iio_mem_nhds hb)

theorem exists_crossing_of_not_laminar {κ : Type} {F : Finset (Finset κ)} [DecidableEq κ]
    (hF : ¬ Laminar F) :
    ∃ X ∈ F, ∃ Y ∈ F, (X \ Y).Nonempty ∧ (X ∩ Y).Nonempty ∧ (Y \ X).Nonempty := by
  by_contra hno
  refine hF fun S hS T hT => ?_
  by_cases h1 : S ⊆ T
  · exact Or.inl h1
  by_cases h2 : T ⊆ S
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr (Finset.disjoint_iff_inter_eq_empty.2 ?_))
  by_contra h3
  exact hno ⟨S, hS, T, hT, Finset.sdiff_nonempty.2 h1, Finset.nonempty_iff_ne_empty.2 h3,
    Finset.sdiff_nonempty.2 h2⟩

theorem not_simultaneousSmoothing {κ : Type} [Fintype κ] [DecidableEq κ]
    {F : Finset (Finset κ)} (hF : ¬ Laminar F) : ¬ SimultaneousSmoothing κ F := by
  rintro ⟨g, hg, hall⟩
  obtain ⟨X, hXF, Y, hYF, hXY, hXiY, hYX⟩ := exists_crossing_of_not_laminar hF
  set d₀ : κ → ℕ := fun _ => 2 with hd₀_def
  have hd₀ : ∀ i, 2 ≤ d₀ i := fun _ => le_rfl
  obtain ⟨ρ, hρPD, hρtr, hJ⟩ := exists_posDef_mixedModularCommutator_ne_zero hd₀ hXY hXiY hYX
  have hρ : IsDensityMatrix ρ := ⟨hρPD.posSemidef, hρtr⟩
  have hJre : (mixedModularCommutator X Y ρ).re ≠ 0 := fun h =>
    hJ (Complex.ext h (mixedModularCommutator_im X Y hρPD.isHermitian))
  set K : ℝ := 1 + ∑ j, ∑ k, |Real.log (eigenvalues (reducedMatrix X ρ) j) -
    Real.log (eigenvalues (reducedMatrix X ρ) k)| with hK_def
  have hK : 0 < K := by positivity
  have hKρ : ∀ j k, eigenvalues (reducedMatrix X ρ) j ≠ 0 →
      eigenvalues (reducedMatrix X ρ) k ≠ 0 → Real.log (eigenvalues (reducedMatrix X ρ) j) -
        Real.log (eigenvalues (reducedMatrix X ρ) k) ≤ K := by
    intro j k _ _
    have h1 := le_abs_self (Real.log (eigenvalues (reducedMatrix X ρ) j) -
      Real.log (eigenvalues (reducedMatrix X ρ) k))
    have h2 : |Real.log (eigenvalues (reducedMatrix X ρ) j) -
        Real.log (eigenvalues (reducedMatrix X ρ) k)| ≤
        ∑ k', |Real.log (eigenvalues (reducedMatrix X ρ) j) -
          Real.log (eigenvalues (reducedMatrix X ρ) k')| :=
      Finset.single_le_sum (f := fun k' => |Real.log (eigenvalues (reducedMatrix X ρ) j) -
        Real.log (eigenvalues (reducedMatrix X ρ) k')|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k)
    have h3 : ∑ k', |Real.log (eigenvalues (reducedMatrix X ρ) j) -
        Real.log (eigenvalues (reducedMatrix X ρ) k')| ≤
        ∑ j', ∑ k', |Real.log (eigenvalues (reducedMatrix X ρ) j') -
          Real.log (eigenvalues (reducedMatrix X ρ) k')| :=
      Finset.single_le_sum (f := fun j' => ∑ k', |Real.log (eigenvalues (reducedMatrix X ρ) j') -
        Real.log (eigenvalues (reducedMatrix X ρ) k')|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    linarith
  set L : ℝ := ∑ j, |Real.log (eigenvalues (reducedMatrix Y ρ) j)| with hL_def
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hLρ : ∀ j, eigenvalues (reducedMatrix Y ρ) j ≠ 0 →
      -Real.log (eigenvalues (reducedMatrix Y ρ) j) ≤ L := fun j _ =>
    (neg_le_abs _).trans (Finset.single_le_sum (f := fun k =>
      |Real.log (eigenvalues (reducedMatrix Y ρ) k)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j))
  obtain ⟨hδ, hc⟩ := gap_pos_and_decayRate_pos hρ hK hKρ hLρ hJre
  set DX := Fintype.card (IdxIn d₀ X) with hDX
  set D := Fintype.card (IdxIn d₀ Y) with hD
  set J := (mixedModularCommutator X Y ρ).re with hJ_def
  set δ := gap K (t0 K L J DX D) (Delta K L J DX D) D with hδ_def
  set c := decayRate K (t0 K L J DX D) (Delta K L J DX D) D with hc_def
  have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε := self_mem_nhdsWithin
  have h2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), g ε < 1 := hg (Iio_mem_nhds one_pos)
  obtain ⟨ε, hε, hgε⟩ := (h1.and h2).exists
  set g' := max (g ε) 0 with hg'_def
  have hg'0 : 0 ≤ g' := le_max_right _ _
  have hg'1 : g' < 1 := max_lt hgε one_pos
  have hDX1 : (1 : ℝ) ≤ DX := by
    have : 0 < DX := Fintype.card_pos_iff.2 ⟨fun i => ⟨0, by have := hd₀ i.1; omega⟩⟩
    exact_mod_cast this
  have hlogDX : 0 ≤ Real.log DX := Real.log_nonneg hDX1
  have hMX : 0 < δ ^ 2 / (2 * (1 + (K + Real.log DX)) ^ 2) := by positivity
  have hMY : 0 < δ ^ 2 / (2 * (1 + L) ^ 2) := by positivity
  have hε2 : 0 < ε ^ 2 / 2 := by positivity
  have hsq : 0 < Real.sqrt (1 - g' ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have hnX := (eventually_exp_neg_lt hMX hε2).mono fun n h => by
    rw [← mul_div_assoc] at h
    exact h.le
  have hnY := (eventually_exp_neg_lt hMY hε2).mono fun n h => by
    rw [← mul_div_assoc] at h
    exact h.le
  have hnc := (eventually_exp_neg_lt (half_pos hc) hsq).mono fun n h => by
    rw [show (n : ℝ) * (c / 2) = c * n / 2 by ring] at h
    exact h
  obtain ⟨n, hn1, hn2, hn3⟩ := (hnX.and (hnY.and hnc)).exists
  obtain ⟨hA, hB⟩ := one_shot_smoothing_fails κ d₀ ρ X Y K L hρ hK hKρ hLρ hJre ε g' n
    hε hg'0 hg'1 hn1 hn2 hn3
  have hρ' : IsSubnormalized
      ((tensorPower ρ n).submatrix (copiesEquiv d₀ n) (copiesEquiv d₀ n)) := by
    refine (isSubnormalized_submatrix_iff _).2 ⟨posSemidef_tensorPower hρ.1 n, ?_⟩
    rw [trace_tensorPower, hρ.2, one_pow, Complex.one_re]
  obtain ⟨σ', hσ', hPσ', hS⟩ := hall (fun i => d₀ i ^ n) _ hρ' ε hε
  have hσeq : σ' = (σ'.submatrix (copiesEquiv d₀ n).symm (copiesEquiv d₀ n).symm).submatrix
      (copiesEquiv d₀ n) (copiesEquiv d₀ n) := by
    rw [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  have hρeq : tensorPower ρ n = ((tensorPower ρ n).submatrix (copiesEquiv d₀ n)
      (copiesEquiv d₀ n)).submatrix (copiesEquiv d₀ n).symm (copiesEquiv d₀ n).symm := by
    rw [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  have hmarg : ∀ S ∈ ({X, Y} : Finset (Finset κ)),
      MinEntropyGE (marginal S (σ'.submatrix (copiesEquiv d₀ n).symm (copiesEquiv d₀ n).symm))
        (n * (vonNeumannEntropy (reducedMatrix S ρ) - δ)) := by
    intro S hSmem
    obtain ⟨ω, hω, hPω, -, hHω⟩ := hA S hSmem
    have hSF : S ∈ F := by
      rcases Finset.mem_insert.1 hSmem with h | h
      · rw [h]
        exact hXF
      · rw [Finset.mem_singleton.1 h]
        exact hYF
    have hσS := hS S hSF
    have hred := reducedMatrix_submatrix_copiesEquiv (d := d₀) n S
    suffices hsuff : MinEntropyGE (reducedMatrix S σ')
        (n * (vonNeumannEntropy (reducedMatrix S ρ) - δ)) by
      rw [hσeq, hred, minEntropyGE_submatrix_iff] at hsuff
      exact hsuff
    refine hσS (ω.submatrix (copiesEquiv d₀ n) (copiesEquiv d₀ n)) _
      ((isSubnormalized_submatrix_iff _).2 hω)
      (by rw [purifiedDistance_submatrix]; exact hPω) ?_
    rw [hred, minEntropyGE_submatrix_iff]
    exact hHω
  refine hB ⟨σ'.submatrix (copiesEquiv d₀ n).symm (copiesEquiv d₀ n).symm,
    (isSubnormalized_submatrix_iff _).2 hσ', ?_, hmarg X (by simp), hmarg Y (by simp)⟩
  rw [hρeq, purifiedDistance_submatrix]
  exact hPσ'.trans (le_max_left _ _)

theorem simultaneous_smoothing_fails : OneShotSmoothingFails :=
  ⟨one_shot_smoothing_fails, fun _ _ _ _ hF => not_simultaneousSmoothing hF⟩

end NotLaminar

end

end B0110
