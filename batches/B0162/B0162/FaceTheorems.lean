module

public import B0162.FaceMatrices

@[expose] public section

namespace B0162

open Finset

theorem face_matrices : ∀ N t : ℕ, 2 ≤ t → t + 1 ≤ N →
    Fintype.card (FaceCol N t) = 2 * ∑ j ∈ range (t + 1), (N - 1).choose j ∧
    t + 4 ≤ 2 * minRank (faceMatrix N t) ∧ minRank (faceMatrix N t) ≤ t + 2 ∧
    (∃ M f, IsCompletion (faceMatrix N t) M ∧ Consistent (faceMatrix N t) f ∧
      (1 / 4 - (t + 1 : ℝ) / (4 * Real.sqrt N)) * 2 ^ Fintype.card (FaceCol N t) ≤
        (∑ j ∈ range ((N - t - 1) / 2 + 1), (N.choose j : ℝ)) *
          2 ^ Fintype.card (FaceCol N t) / 2 ^ (N + 1) ∧
      (∑ j ∈ range ((N - t - 1) / 2 + 1), (N.choose j : ℝ)) *
          2 ^ Fintype.card (FaceCol N t) / 2 ^ (N + 1) ≤ ((solutions M f).card : ℝ)) ∧
    (2 * (t + 1 : ℝ) ≤ Real.sqrt N →
      (SimpleGraph.addCayley (generatingSet (faceMatrix N t))).Colorable (6 * N)) ∧
    ∀ (k : ℕ) (w : (FaceCol N t → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2)),
      IsBroadcast (faceMatrix N t) w → minRank (faceMatrix N t) ≤ k := by
  intro N t ht htN
  obtain ⟨M, rfl⟩ := exists_succ_eq N (by omega)
  have hι : ∀ x : FaceRow (M + 1) t, x.1 ≠ 0 := fun x => ne_zero_of_le_alternation htN x.2
  have hsize : ∀ x : FaceRow (M + 1) t, M + 1 - t ≤ hammingNorm x.1 :=
    fun x => (faceRow_alternation x).trans (alternation_le_hammingNorm _)
  have h0 : M + 1 - t ≤ alternation (constantVector (M + 1) (-1)) := by
    rw [alternation_constantVector (by decide)]
    omega
  refine ⟨card_faceCol _ t htN, two_mul_minRank_faceMatrix_ge htN, minRank_faceMatrix_le htN,
    ?_, fun hsq => ?_, fun k w hw => minRank_le_of_isBroadcast_of_fintype _ w hw⟩
  · rw [faceMatrix_eq]
    exact exists_solutions_ball_facePattern htN hι hsize
      (j₀ := ⟨constantVector (M + 1) (-1), fun _ => show (-1 : SignType) ≠ 0 by decide,
        h0⟩) rfl
      fun k => ⟨⟨Function.update (constantVector (M + 1) (-1)) k 1,
        update_constantVector_ne_zero k, le_alternation_update ht k⟩, rfl⟩
  · rw [faceMatrix_eq]
    have hB := four_mul_sum_choose_ge (M + 1) t htN hsq
    rw [← card_hammingNorm_le (M + 1) ((M + 1 - t - 1) / 2) (by omega)] at hB
    obtain ⟨c, hc⟩ := exists_cover_translates (by omega) _ hB
    have := colorable_facePattern (κ := fun v : FaceCol (M + 1) t => v.1) hι hsize
      (ρ := (M + 1 - t - 1) / 2) (by omega) c fun w => by
        obtain ⟨m, hm⟩ := hc w
        exact ⟨m, by simpa using hm⟩
    rwa [show 2 * (3 * (M + 1)) = 6 * (M + 1) by ring] at this

theorem card_cubeVertex (N : ℕ) : Fintype.card (CubeVertex N) = 2 ^ N := by
  rw [Fintype.card_of_subtype (univ.filter fun v : Fin N → SignType => ∀ j, v j ≠ 0) (by simp),
    card_full_vectors]

theorem all_faces_matrices : ∀ N t : ℕ, t + 1 ≤ N →
    Fintype.card (CubeVertex N) = 2 ^ N ∧
    t + 4 ≤ 2 * minRank (allFacesMatrix N t) ∧ minRank (allFacesMatrix N t) ≤ t + 2 ∧
    ∃ M f, IsCompletion (allFacesMatrix N t) M ∧ Consistent (allFacesMatrix N t) f ∧
      (1 / 4 - (t + 1 : ℝ) / (4 * Real.sqrt N)) * 2 ^ (2 ^ N) ≤ ((solutions M f).card : ℝ) := by
  intro N t htN
  have hι : ∀ x : CubeFace N t, x.1 ≠ 0 := fun x => ne_zero_of_le_hammingNorm htN x.2
  have hsize : ∀ x : CubeFace N t, N - t ≤ hammingNorm x.1 := fun x => x.2
  refine ⟨card_cubeVertex N, ?_, ?_, ?_⟩
  · rw [allFacesMatrix_eq]
    exact two_mul_minRank_ge_support htN hsize (fun x hx => ⟨⟨x, hx⟩, rfl⟩)
      (fun v hv => ⟨⟨v, hv⟩, rfl⟩)
      ⟨constantVector N 1, show N - t ≤ hammingNorm (constantVector N 1) by
        rw [hammingNorm_constantVector (by decide)]; omega⟩
  · rw [allFacesMatrix_eq]
    exact minRank_facePattern_le htN (fun v => v.2) fun x => exists_castLE_ne_zero htN x.2
  · rw [allFacesMatrix_eq, ← card_cubeVertex]
    exact exists_solutions_facePattern htN hι hsize
      (j₀ := ⟨constantVector N (-1), fun _ => show (-1 : SignType) ≠ 0 by decide⟩) rfl
      fun k => ⟨⟨Function.update (constantVector N (-1)) k 1,
        update_constantVector_ne_zero k⟩, rfl⟩

theorem nine_mul_le_cube {t : ℕ} (ht : 3 ≤ t) : 9 * t ≤ t ^ 3 := by
  have h : 9 ≤ t * t := Nat.mul_le_mul ht ht
  calc 9 * t ≤ (t * t) * t := Nat.mul_le_mul_right t h
    _ = t ^ 3 := by ring

theorem choose_le_pow' (n k : ℕ) : n.choose k ≤ n ^ k := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose n k
  have h2 := Nat.descFactorial_le_pow n k
  have h3 := Nat.factorial_pos k
  calc n.choose k ≤ k.factorial * n.choose k := Nat.le_mul_of_pos_left _ h3
    _ = n.descFactorial k := h1.symm
    _ ≤ n ^ k := h2

theorem card_faceCol_cube_le {t : ℕ} (ht : 3 ≤ t) :
    Fintype.card (FaceCol (t ^ 3) t) ≤ t ^ (4 * t) := by
  have htN : t + 1 ≤ t ^ 3 := by have := nine_mul_le_cube ht; omega
  rw [card_faceCol _ t htN]
  have hsum : ∑ j ∈ range (t + 1), (t ^ 3 - 1).choose j ≤ (t + 1) * (t ^ 3) ^ t := by
    calc ∑ j ∈ range (t + 1), (t ^ 3 - 1).choose j ≤ ∑ j ∈ range (t + 1), (t ^ 3) ^ t := by
          refine sum_le_sum fun j hj => ?_
          rw [mem_range] at hj
          calc (t ^ 3 - 1).choose j ≤ (t ^ 3 - 1) ^ j := choose_le_pow' _ _
            _ ≤ (t ^ 3) ^ j := Nat.pow_le_pow_left (Nat.sub_le _ _) _
            _ ≤ (t ^ 3) ^ t := Nat.pow_le_pow_right (by positivity) (by omega)
      _ = (t + 1) * (t ^ 3) ^ t := by rw [sum_const, card_range, smul_eq_mul]
  have htt : 2 * (t + 1) ≤ t ^ t := by
    have h1 : t ^ 3 ≤ t ^ t := Nat.pow_le_pow_right (by omega) ht
    have h2 : 2 * (t + 1) ≤ t ^ 3 := by have := nine_mul_le_cube ht; omega
    omega
  calc 2 * ∑ j ∈ range (t + 1), (t ^ 3 - 1).choose j ≤ 2 * ((t + 1) * (t ^ 3) ^ t) :=
        Nat.mul_le_mul_left 2 hsum
    _ = 2 * (t + 1) * t ^ (3 * t) := by rw [← pow_mul]; ring
    _ ≤ t ^ t * t ^ (3 * t) := Nat.mul_le_mul_right _ htt
    _ = t ^ (4 * t) := by rw [← pow_add]; ring_nf

theorem four_le_card_faceCol_cube {t : ℕ} (ht : 3 ≤ t) : 4 ≤ Fintype.card (FaceCol (t ^ 3) t) := by
  have htN : t + 1 ≤ t ^ 3 := by have := nine_mul_le_cube ht; omega
  rw [card_faceCol _ t htN]
  have h1 : (t ^ 3 - 1).choose 1 ≤ ∑ j ∈ range (t + 1), (t ^ 3 - 1).choose j :=
    single_le_sum (f := fun j => (t ^ 3 - 1).choose j) (fun _ _ => Nat.zero_le _)
      (mem_range.2 (by omega))
  rw [Nat.choose_one_right] at h1
  have : 27 ≤ t ^ 3 := by have := nine_mul_le_cube ht; omega
  omega

theorem sqrt_cube (t : ℕ) : Real.sqrt ((t ^ 3 : ℕ) : ℝ) = (t : ℝ) ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg t)]
  norm_num

theorem log_over_log_log : ∀ t : ℕ, 3 ≤ t →
    Real.logb 2 (Fintype.card (FaceCol (t ^ 3) t)) /
        Real.logb 2 (Real.logb 2 (Fintype.card (FaceCol (t ^ 3) t))) / 8 ≤
      (minRank (faceMatrix (t ^ 3) t) : ℝ) ∧
    ∃ M f, IsCompletion (faceMatrix (t ^ 3) t) M ∧ Consistent (faceMatrix (t ^ 3) t) f ∧
      (1 / 4 - (t + 1 : ℝ) / (4 * (t : ℝ) ^ ((3 : ℝ) / 2))) *
          2 ^ Fintype.card (FaceCol (t ^ 3) t) ≤ ((solutions M f).card : ℝ) := by
  intro t ht
  have htN : t + 1 ≤ t ^ 3 := by have := nine_mul_le_cube ht; omega
  have hface := face_matrices (t ^ 3) t (by omega) htN
  refine ⟨?_, ?_⟩
  · set n := Fintype.card (FaceCol (t ^ 3) t)
    have hmr := hface.2.1
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast four_le_card_faceCol_cube ht
    have hnle : (n : ℝ) ≤ (t : ℝ) ^ (4 * t) := by exact_mod_cast card_faceCol_cube_le ht
    have htR : (3 : ℝ) ≤ t := by exact_mod_cast ht
    have hnpos : (0 : ℝ) < n := by linarith
    set L := Real.logb 2 n
    have hL2 : 2 ≤ L := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hnpos]
      rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
      exact hn4
    have hLle : L ≤ 4 * t * Real.logb 2 t := by
      calc L ≤ Real.logb 2 ((t : ℝ) ^ (4 * t)) :=
            Real.logb_le_logb_of_le (by norm_num) hnpos hnle
        _ = 4 * t * Real.logb 2 t := by rw [Real.logb_pow]; push_cast; ring
    have hlogL : 1 ≤ Real.logb 2 L := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
      rw [Real.rpow_one]
      linarith
    have hlogt : 0 ≤ Real.logb 2 t := Real.logb_nonneg (by norm_num) (by linarith)
    have hkey : L ≤ 4 * t * Real.logb 2 L := by
      by_cases hLt : (t : ℝ) ≤ L
      · have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hLt
        nlinarith
      · nlinarith
    have hdiv : L / Real.logb 2 L ≤ 4 * t := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hmrR : (t : ℝ) + 4 ≤ 2 * (minRank (faceMatrix (t ^ 3) t) : ℝ) := by exact_mod_cast hmr
    linarith
  · obtain ⟨M, f, hM, hf, h, h'⟩ := hface.2.2.2.1
    refine ⟨M, f, hM, hf, ?_⟩
    rw [sqrt_cube] at h
    exact h.trans h'

end B0162
