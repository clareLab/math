module

public import B0092.Sofic.Orthogonal

@[expose] public section

namespace B0092

open Finset Matrix B0034 B0034.Statements B0092.Statements

universe u

theorem latticePreimage_monomialMatrix_index {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (latticePreimage (monomialMatrix σ fun _ => (1 : ℚ))).index = 1 := by
  rw [AddSubgroup.index_eq_one, eq_top_iff]
  intro x _
  rw [mem_latticePreimage]
  refine ⟨(monomialMatrix σ fun _ => (1 : ℤ)) *ᵥ x, fun i => ?_⟩
  have h := RingHom.map_mulVec (Int.castRingHom ℚ) (monomialMatrix σ fun _ => (1 : ℤ)) x i
  have e : (monomialMatrix σ fun _ => (1 : ℤ)).map (Int.castRingHom ℚ) =
      monomialMatrix σ fun _ => (1 : ℚ) := by
    rw [monomialMatrix_map]
    simp
  rw [e] at h
  exact h

theorem exists_perm_orthogonal_models {G : Type*} [Group G] (hs : IsSofic G) (F : Finset G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) ℚ), 0 < n ∧
      (∀ g, A g ∈ Matrix.orthogonalGroup (Fin n) ℚ) ∧ A 1 = 1 ∧
      (∀ g ∈ F, ∀ h ∈ F, hsNorm ((A (g * h) - A g * A h).map ((↑) : ℚ → ℝ)) ≤ ε) ∧
      (∀ g ∈ F, g ≠ 1 → 1 ≤ hsNorm ((A g - 1).map ((↑) : ℚ → ℝ))) ∧
      ∀ g, (latticePreimage (A g)).index = 1 := by
  classical
  obtain ⟨m, σ, hm, hσ1, hdef, hfix⟩ := hs F (min (ε ^ 2 / 4) (1 / 2))
    (lt_min (by positivity) (by norm_num))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hone : ∀ (τ : Equiv.Perm (Fin m)) (j : Fin m), (fun _ => (1 : ℚ)) j = 1 ∨
      (fun _ => (1 : ℚ)) j = -1 := fun _ _ => Or.inl rfl
  refine ⟨m, fun g => monomialMatrix (σ g) fun _ => 1, hm, fun g => ?_, ?_, fun g hg h hh => ?_,
    fun g hg hg1 => ?_, fun g => latticePreimage_monomialMatrix_index (σ g)⟩
  · rw [Matrix.mem_orthogonalGroup_iff']
    exact transpose_mul_monomialMatrix _ _ fun _ => one_mul 1
  · show monomialMatrix (σ 1) (fun _ => (1 : ℚ)) = 1
    rw [hσ1, monomialMatrix_one]
  · have e1 : monomialMatrix (σ g) (fun _ => (1 : ℚ)) * monomialMatrix (σ h) (fun _ => 1) =
        monomialMatrix (σ g * σ h) fun _ => 1 := by
      rw [monomialMatrix_mul]
      simp
    beta_reduce
    rw [e1]
    have hb := (differingColumns_bounds (σ (g * h)) (σ g * σ h) (fun _ => (1 : ℚ))
      (fun _ => 1) (hone (σ g) ) (hone (σ g))).2
    have hD : (differingColumns (monomialMatrix (σ (g * h)) fun _ => (1 : ℚ))
        (monomialMatrix (σ g * σ h) fun _ => 1)).card =
        (univ.filter fun x => σ (g * h) x ≠ σ g (σ h x)).card := by
      congr 1
      ext l
      rw [mem_differingColumns_monomialMatrix (a := fun _ => (1 : ℚ)) (l := l) one_ne_zero,
        mem_filter]
      simp
    rw [hD] at hb
    have h2 := hdef g hg h hh
    have hsq : hsNorm ((monomialMatrix (σ (g * h)) (fun _ => (1 : ℚ)) -
        monomialMatrix (σ g * σ h) fun _ => 1).map ((↑) : ℚ → ℝ)) ^ 2 ≤ ε ^ 2 := by
      rw [hsNorm_map_sq, div_le_iff₀ hm']
      have hbR : ((∑ i, ∑ j, (monomialMatrix (σ (g * h)) (fun _ => (1 : ℚ)) -
          monomialMatrix (σ g * σ h) fun _ => 1 : Matrix (Fin m) (Fin m) ℚ) i j ^ 2 : ℚ) : ℝ) ≤
          4 * ((univ.filter fun x => σ (g * h) x ≠ σ g (σ h x)).card : ℝ) := by
        have : (((∑ i, ∑ j, (monomialMatrix (σ (g * h)) (fun _ => (1 : ℚ)) -
            monomialMatrix (σ g * σ h) fun _ => 1 : Matrix (Fin m) (Fin m) ℚ) i j ^ 2 : ℚ)) : ℝ) ≤
            ((4 * ((univ.filter fun x => σ (g * h) x ≠ σ g (σ h x)).card : ℚ) : ℚ) : ℝ) := by
          exact_mod_cast hb
        exact_mod_cast this
      have h3 : min (ε ^ 2 / 4) (1 / 2) * m ≤ ε ^ 2 / 4 * m :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hm'.le
      linarith
    have := abs_le_of_sq_le_sq' hsq hε.le
    exact this.2
  · have hb := (differingColumns_bounds (σ g) 1 (fun _ => (1 : ℚ)) (fun _ => 1)
      (hone (σ g)) (hone (σ g))).1
    have hD : (differingColumns (monomialMatrix (σ g) fun _ => (1 : ℚ))
        (monomialMatrix 1 fun _ => 1)).card = (univ.filter fun x => σ g x ≠ x).card := by
      congr 1
      ext l
      rw [mem_differingColumns_monomialMatrix (a := fun _ => (1 : ℚ)) (l := l) one_ne_zero,
        mem_filter]
      simp
    rw [hD, monomialMatrix_one] at hb
    have hsplit : (univ.filter fun x => σ g x = x).card +
        (univ.filter fun x => σ g x ≠ x).card = m := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
        (fun x => σ g x = x)
      rwa [card_univ, Fintype.card_fin] at this
    have hs' : ((univ.filter fun x => σ g x = x).card : ℝ) +
        (univ.filter fun x => σ g x ≠ x).card = m := by exact_mod_cast hsplit
    have h2 := hfix g hg hg1
    have h3 : min (ε ^ 2 / 4) (1 / 2) * (m : ℝ) ≤ 1 / 2 * (m : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hm'.le
    have hsq : 1 ≤ hsNorm ((monomialMatrix (σ g) (fun _ => (1 : ℚ)) - 1).map
        ((↑) : ℚ → ℝ)) ^ 2 := by
      rw [hsNorm_map_sq, le_div_iff₀ hm']
      have hbR : 2 * ((univ.filter fun x => σ g x ≠ x).card : ℝ) ≤
          ((∑ i, ∑ j, (monomialMatrix (σ g) (fun _ => (1 : ℚ)) - 1 :
            Matrix (Fin m) (Fin m) ℚ) i j ^ 2 : ℚ) : ℝ) := by
        have : ((2 * ((univ.filter fun x => σ g x ≠ x).card : ℚ) : ℚ) : ℝ) ≤
            (((∑ i, ∑ j, (monomialMatrix (σ g) (fun _ => (1 : ℚ)) - 1 :
              Matrix (Fin m) (Fin m) ℚ) i j ^ 2 : ℚ)) : ℝ) := by
          exact_mod_cast hb
        exact_mod_cast this
      linarith
    have h0 := hsNorm_nonneg ((monomialMatrix (σ g) (fun _ => (1 : ℚ)) - 1).map
      ((↑) : ℚ → ℝ))
    beta_reduce
    nlinarith

theorem sofic_iff_rational_orthogonal (G : Type u) [Group G] :
    (IsSofic G ↔ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) ℚ), 0 < n ∧
        (∀ g, A g ∈ Matrix.orthogonalGroup (Fin n) ℚ) ∧ A 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, hsNorm ((A (g * h) - A g * A h).map ((↑) : ℚ → ℝ)) ≤ ε) ∧
        (∀ g ∈ F, g ≠ 1 → 1 ≤ hsNorm ((A g - 1).map ((↑) : ℚ → ℝ))) ∧
        ∀ g, (latticePreimage (A g)).index = 1) ∧
    (IsSofic G ↔ ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) ℚ), 0 < n ∧
        (∀ g, A g ∈ Matrix.orthogonalGroup (Fin n) ℚ) ∧
        (∀ g ∈ F, ∀ h ∈ F, hsNorm ((A (g * h) - A g * A h).map ((↑) : ℚ → ℝ)) ≤ ε) ∧
        (∀ g ∈ F, g ≠ 1 → c g ≤ hsNorm ((A g - 1).map ((↑) : ℚ → ℝ))) ∧
        ∀ g ∈ F, Real.log ((latticePreimage (A g)).index : ℝ) ≤ ε * n) := by
  have h12 := fun (hs : IsSofic G) (F : Finset G) (ε : ℝ) (hε : 0 < ε) =>
    exists_perm_orthogonal_models hs F hε
  have h23 : (∀ (F : Finset G) (ε : ℝ), 0 < ε →
      ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) ℚ), 0 < n ∧
        (∀ g, A g ∈ Matrix.orthogonalGroup (Fin n) ℚ) ∧ A 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, hsNorm ((A (g * h) - A g * A h).map ((↑) : ℚ → ℝ)) ≤ ε) ∧
        (∀ g ∈ F, g ≠ 1 → 1 ≤ hsNorm ((A g - 1).map ((↑) : ℚ → ℝ))) ∧
        ∀ g, (latticePreimage (A g)).index = 1) →
      ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
        ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) ℚ), 0 < n ∧
          (∀ g, A g ∈ Matrix.orthogonalGroup (Fin n) ℚ) ∧
          (∀ g ∈ F, ∀ h ∈ F, hsNorm ((A (g * h) - A g * A h).map ((↑) : ℚ → ℝ)) ≤ ε) ∧
          (∀ g ∈ F, g ≠ 1 → c g ≤ hsNorm ((A g - 1).map ((↑) : ℚ → ℝ))) ∧
          ∀ g ∈ F, Real.log ((latticePreimage (A g)).index : ℝ) ≤ ε * n := by
    intro h2
    refine ⟨fun _ => 1, fun _ _ => one_pos, fun F ε hε => ?_⟩
    obtain ⟨n, A, hn, hAo, -, hdef, hsep, hidx⟩ := h2 F ε hε
    refine ⟨n, A, hn, hAo, hdef, hsep, fun g _ => ?_⟩
    rw [hidx g, Nat.cast_one, Real.log_one]
    positivity
  have h31 : (∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (ε : ℝ), 0 < ε →
        ∃ (n : ℕ) (A : G → Matrix (Fin n) (Fin n) ℚ), 0 < n ∧
          (∀ g, A g ∈ Matrix.orthogonalGroup (Fin n) ℚ) ∧
          (∀ g ∈ F, ∀ h ∈ F, hsNorm ((A (g * h) - A g * A h).map ((↑) : ℚ → ℝ)) ≤ ε) ∧
          (∀ g ∈ F, g ≠ 1 → c g ≤ hsNorm ((A g - 1).map ((↑) : ℚ → ℝ))) ∧
          ∀ g ∈ F, Real.log ((latticePreimage (A g)).index : ℝ) ≤ ε * n) → IsSofic G := by
    rintro ⟨c, hc, h⟩
    exact isSofic_of_orthogonal_models c hc h
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨fun h => h23 (h12 h), h31⟩⟩

end B0092
