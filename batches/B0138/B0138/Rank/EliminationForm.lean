module

public import B0138.Matrix.Interpolation
public import B0138.Rank.Correction

@[expose] public section

namespace B0138

open Finset B0055 Function Matrix MultilinearSystem

section Forms

variable {K : Type} [Field K] {n d : ℕ}

theorem isMultilinearOn_linearMap_apply (φ : (Fin n → K) →ₗ[K] K) (i : Fin d) :
    IsMultilinearOn {i} fun h : Fin d → Fin n → K => φ (h i) where
  eq_of_eqOn h h' hh := by rw [hh i (mem_singleton_self i)]
  map_add h j hj a b := by
    rw [mem_singleton.1 hj, update_self, update_self, update_self, map_add]
  map_smul h j hj t a := by
    rw [mem_singleton.1 hj, update_self, update_self, map_smul, smul_eq_mul]

theorem form_update_eq_sum {s : Finset (Fin d)} {f : (Fin d → Fin n → K) → K}
    (hf : IsMultilinearOn s f) (z : Fin d → Fin n → K) {i : Fin d} (hi : i ∈ s)
    (y : Fin n → K) : f (update z i y) = ∑ j, y j * f (update z i (Pi.single j 1)) := by
  let φ : (Fin n → K) →ₗ[K] K :=
    { toFun := fun v => f (update z i v)
      map_add' := fun u v => hf.map_add z i hi u v
      map_smul' := fun c v => hf.map_smul z i hi c v }
  calc f (update z i y) = φ y := rfl
    _ = φ (∑ j, y j • Pi.single j 1) := by rw [← pi_eq_sum_univ' y]
    _ = ∑ j, y j * f (update z i (Pi.single j 1)) := by
      rw [map_sum]
      simp only [map_smul, smul_eq_mul]
      rfl

theorem form_update_sub_add {V : Type} [AddCommGroup V] [Module K V] {s : Finset (Fin d)}
    {f : (Fin d → V) → K} (hf : IsMultilinearOn s f) (z : Fin d → V) (i : Fin d) (a b : V) :
    f (update z i (a + b)) - f (update z i 0) =
      (f (update z i a) - f (update z i 0)) + (f (update z i b) - f (update z i 0)) := by
  by_cases hi : i ∈ s
  · have h0 : f (update z i 0) = 0 := by
      have h := hf.map_smul z i hi 0 0
      rwa [zero_smul, zero_mul] at h
    rw [hf.map_add z i hi, h0]
    ring
  · have hc : ∀ x, f (update z i x) = f z := fun x =>
      hf.eq_of_eqOn _ _ (update_apply_of_notMem hi z x)
    rw [hc, hc, hc, hc]
    ring

theorem form_update_sub_smul {V : Type} [AddCommGroup V] [Module K V] {s : Finset (Fin d)}
    {f : (Fin d → V) → K} (hf : IsMultilinearOn s f) (z : Fin d → V) (i : Fin d) (c : K)
    (a : V) : f (update z i (c • a)) - f (update z i 0) =
      c * (f (update z i a) - f (update z i 0)) := by
  by_cases hi : i ∈ s
  · have h0 : f (update z i 0) = 0 := by
      have h := hf.map_smul z i hi 0 0
      rwa [zero_smul, zero_mul] at h
    rw [hf.map_smul z i hi, h0]
    ring
  · have hc : ∀ x, f (update z i x) = f z := fun x =>
      hf.eq_of_eqOn _ _ (update_apply_of_notMem hi z x)
    rw [hc, hc, hc]
    ring

theorem isMultilinearOn_comp_linearMap {V : Type} [AddCommGroup V] [Module K V]
    {s : Finset (Fin d)} {f : (Fin d → V) → K} (hf : IsMultilinearOn s f)
    (ψ : Fin d → V →ₗ[K] V) : IsMultilinearOn s fun h => f fun i => ψ i (h i) := by
  have e : ∀ (h : Fin d → V) (i : Fin d) (x : V),
      (fun j => ψ j (update h i x j)) = update (fun j => ψ j (h j)) i (ψ i x) := by
    intro h i x
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self, update_self]
    · rw [update_of_ne hj, update_of_ne hj]
  refine ⟨fun h h' hh => hf.eq_of_eqOn _ _ fun i hi => congrArg (ψ i) (hh i hi),
    fun h i hi a b => ?_, fun h i hi r a => ?_⟩
  · show f (fun j => ψ j (update h i (a + b) j)) =
      f (fun j => ψ j (update h i a j)) + f (fun j => ψ j (update h i b j))
    rw [e, e, e, map_add]
    exact hf.map_add _ i hi _ _
  · show f (fun j => ψ j (update h i (r • a) j)) = r * f (fun j => ψ j (update h i a j))
    rw [e, e, map_smul]
    exact hf.map_smul _ i hi _ _

theorem vecCons_eq_update (x₀ y : Fin n → K) : ![x₀, y] = update ![x₀, 0] 1 y := by
  funext l
  fin_cases l <;> simp

theorem vecCons_eq_update_zero (x y : Fin n → K) : ![x, y] = update ![0, y] 0 x := by
  funext l
  fin_cases l <;> simp

theorem snoc_eq_vecCons {W : Type} (h : Fin 3 → W) (y : W) :
    Fin.snoc h y = ![h 0, h 1, h 2, y] := by
  funext l
  fin_cases l <;> rfl

end Forms

section Fibre

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}

omit [Fintype K] [DecidableEq K] in
theorem partitionRankLE_card (S : (Fin 4 → Fin n → K) →ₘₗ[K] K) :
    Statements.PartitionRankLE ⇑S n := by
  have hb : ∀ i : Fin n, IsMultilinearOn ({0} : Finset (Fin 4))ᶜ
      fun h : Fin 4 → Fin n → K => S (update h 0 (Pi.single i 1)) := fun i => by
    have h := isMultilinearOn_update_erase (isMultilinearOn_of_multilinearMap S) 0
      (Pi.single i 1)
    rwa [show (univ.erase 0 : Finset (Fin 4)) = {0}ᶜ by decide] at h
  have h := partitionRankLE_of_sum_mul (by norm_num) (fun _ : Fin n => ({0} : Finset (Fin 4)))
    (fun i h => (LinearMap.proj i : (Fin n → K) →ₗ[K] K) (h 0))
    (fun i h => S (update h 0 (Pi.single i 1))) (fun _ => ⟨by decide, by decide⟩)
    (fun i => isMultilinearOn_linearMap_apply _ 0) hb (T := ⇑S) fun h => by
      have e := form_update_eq_sum (isMultilinearOn_of_multilinearMap S) h (mem_univ 0) (h 0)
      rw [update_eq_self] at e
      exact e
  rwa [Fintype.card_fin] at h

theorem analyticRankLE_zero {r : ℝ} (hr : 0 ≤ r) :
    AnalyticRankLE (0 : (Fin 4 → Fin n → K) →ₘₗ[K] K) r := by
  have hk : kernelCount (0 : (Fin 4 → Fin n → K) →ₘₗ[K] K) =
      Fintype.card (Fin n → K) ^ 3 := by
    unfold kernelCount
    rw [filter_true_of_mem fun h _ y => rfl, card_univ, Fintype.card_fun, Fintype.card_fin]
  unfold AnalyticRankLE
  rw [hk]
  have h1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) ^ r :=
    Real.one_le_rpow (by exact_mod_cast Fintype.card_pos) hr
  push_cast
  calc ((Fintype.card (Fin n → K) : ℝ)) ^ 3 = 1 * (Fintype.card (Fin n → K) : ℝ) ^ 3 :=
        (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

theorem card_filter_kernel_eq (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (x : Fin 2 → Fin n → K) :
    #(univ.filter fun z : Fin n → K => ∀ w, T ![x 0, x 1, z, w] = 0) =
      Fintype.card K ^ (n - (fibreMatrix T x).rank) := by
  classical
  set M := fibreMatrix T x
  have hset : (univ.filter fun z : Fin n → K => ∀ w, T ![x 0, x 1, z, w] = 0) =
      univ.filter fun z => z ∈ LinearMap.ker Mᵀ.mulVecLin := by
    refine filter_congr fun z _ => ?_
    rw [LinearMap.mem_ker, mulVecLin_apply]
    constructor
    · intro h
      funext j
      rw [mulVec_transpose_fibreMatrix]
      exact h _
    · intro h w
      rw [apply_eq_dotProduct_mulVec, dotProduct_mulVec, ← mulVec_transpose, h, zero_dotProduct]
  rw [hset, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card (α := LinearMap.ker Mᵀ.mulVecLin),
    Module.card_eq_pow_finrank (K := K) (V := LinearMap.ker Mᵀ.mulVecLin)]
  congr 1
  have hrn := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hr : M.rank = Module.finrank K (LinearMap.range Mᵀ.mulVecLin) := by
    rw [← rank_transpose M]
    rfl
  omega

omit [Fintype K] [DecidableEq K] in
theorem rank_sum_le {ι m n' : Type} [Fintype m] [Fintype n'] (s : Finset ι)
    (M : ι → Matrix m n' K) : (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (rank_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem kernelCount_eq_sum (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) :
    kernelCount T = ∑ x : Fin n → K, ∑ y : Fin n → K,
      #(univ.filter fun z : Fin n → K => ∀ w, T ![x, y, z, w] = 0) := by
  let E : (Fin 3 → Fin n → K) ≃ (Fin n → K) × (Fin n → K) × (Fin n → K) :=
    { toFun := fun h => (h 0, h 1, h 2)
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun h => by
        funext l
        fin_cases l <;> rfl
      right_inv := fun p => rfl }
  unfold kernelCount
  rw [card_filter, Fintype.sum_equiv E _
    (fun p => if ∀ w, T ![p.1, p.2.1, p.2.2, w] = 0 then 1 else 0)
    fun h => by simp only [snoc_eq_vecCons]; exact if_congr Iff.rfl rfl rfl]
  simp only [Fintype.sum_prod_type, card_filter]

theorem card_mul_rpow_le_sum (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (x : Fin n → K)
    (Y : Finset (Fin n → K)) {κ : ℝ}
    (hY : ∀ y ∈ Y, ((fibreMatrix T ![x, y]).rank : ℝ) ≤ κ) :
    (#Y : ℝ) * (Fintype.card K : ℝ) ^ ((n : ℝ) - κ) ≤
      ∑ y, (#(univ.filter fun z : Fin n → K => ∀ w, T ![x, y, z, w] = 0) : ℝ) := by
  have hq : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  calc (#Y : ℝ) * (Fintype.card K : ℝ) ^ ((n : ℝ) - κ) =
        ∑ y ∈ Y, (Fintype.card K : ℝ) ^ ((n : ℝ) - κ) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ Y, (#(univ.filter fun z : Fin n → K => ∀ w, T ![x, y, z, w] = 0) : ℝ) := by
        refine sum_le_sum fun y hy => ?_
        have hr : (fibreMatrix T ![x, y]).rank ≤ n := rank_le_width _
        rw [show #(univ.filter fun z : Fin n → K => ∀ w, T ![x, y, z, w] = 0) =
          Fintype.card K ^ (n - (fibreMatrix T ![x, y]).rank) from card_filter_kernel_eq T ![x, y],
          Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_sub hr]
        exact Real.rpow_le_rpow_of_exponent_le hq (by linarith [hY y hy])
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ Y) fun _ _ _ => Nat.cast_nonneg _

theorem analyticRankLE_of_sum (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (ρ : ℝ)
    (h : ∀ x : Fin n → K, ((Fintype.card K : ℝ) ^ n) ^ 2 ≤ (Fintype.card K : ℝ) ^ ρ *
      ∑ y, (#(univ.filter fun z : Fin n → K => ∀ w, T ![x, y, z, w] = 0) : ℝ)) :
    AnalyticRankLE T ρ := by
  unfold AnalyticRankLE
  rw [kernelCount_eq_sum, Fintype.card_fun, Fintype.card_fin]
  push_cast
  calc ((Fintype.card K : ℝ) ^ n) ^ 3 = ∑ x : Fin n → K, ((Fintype.card K : ℝ) ^ n) ^ 2 := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ∑ x : Fin n → K, (Fintype.card K : ℝ) ^ ρ *
        ∑ y, (#(univ.filter fun z : Fin n → K => ∀ w, T ![x, y, z, w] = 0) : ℝ) :=
        sum_le_sum fun x _ => h x
    _ = _ := by rw [mul_sum]

end Fibre

section Bilinear

variable {K : Type} [Field K] {n : ℕ}

theorem apply_eq_toLinearMap_left (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (p q z w : Fin n → K) :
    T ![p, q, z, w] = T.toLinearMap ![0, q, z, w] 0 p := by
  rw [MultilinearMap.toLinearMap_apply]
  congr 1
  funext l
  fin_cases l <;> rfl

theorem apply_eq_toLinearMap_right (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (p q z w : Fin n → K) :
    T ![p, q, z, w] = T.toLinearMap ![p, 0, z, w] 1 q := by
  rw [MultilinearMap.toLinearMap_apply]
  congr 1
  funext l
  fin_cases l <;> rfl

theorem apply_add_left (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (p p' q z w : Fin n → K) :
    T ![p + p', q, z, w] = T ![p, q, z, w] + T ![p', q, z, w] := by
  simp only [apply_eq_toLinearMap_left T _ q z w, map_add]

theorem apply_add_right (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (p q q' z w : Fin n → K) :
    T ![p, q + q', z, w] = T ![p, q, z, w] + T ![p, q', z, w] := by
  simp only [apply_eq_toLinearMap_right T p _ z w, map_add]

theorem apply_smul_right (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (c : K) (p q z w : Fin n → K) :
    T ![p, c • q, z, w] = c * T ![p, q, z, w] := by
  simp only [apply_eq_toLinearMap_right T p _ z w, map_smul, smul_eq_mul]

theorem apply_neg_right (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) (p q z w : Fin n → K) :
    T ![p, -q, z, w] = -T ![p, q, z, w] := by
  simp only [apply_eq_toLinearMap_right T p _ z w, map_neg]

theorem apply_sum_smul_left (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) {ι : Type} (s : Finset ι)
    (r : ι → K) (p : ι → Fin n → K) (q z w : Fin n → K) :
    T ![∑ i ∈ s, r i • p i, q, z, w] = ∑ i ∈ s, r i * T ![p i, q, z, w] := by
  simp only [apply_eq_toLinearMap_left T _ q z w, map_sum, map_smul, smul_eq_mul]

theorem apply_sum_smul_right (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) {ι : Type} (s : Finset ι)
    (r : ι → K) (p : Fin n → K) (q : ι → Fin n → K) (z w : Fin n → K) :
    T ![p, ∑ i ∈ s, r i • q i, z, w] = ∑ i ∈ s, r i * T ![p, q i, z, w] := by
  simp only [apply_eq_toLinearMap_right T p _ z w, map_sum, map_smul, smul_eq_mul]

theorem apply_sum_right (T : (Fin 4 → Fin n → K) →ₘₗ[K] K) {ι : Type} (s : Finset ι)
    (p : Fin n → K) (q : ι → Fin n → K) (z w : Fin n → K) :
    T ![p, ∑ i ∈ s, q i, z, w] = ∑ i ∈ s, T ![p, q i, z, w] := by
  simp only [apply_eq_toLinearMap_right T p _ z w, map_sum]

noncomputable def normalizedMatrix {ℓ c : ℕ} (V U : Matrix (Fin n) (Fin n) K)
    (e : Fin n ≃ Fin ℓ ⊕ Fin c) (M : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin ℓ ⊕ Fin c) (Fin ℓ ⊕ Fin c) K :=
  (V * M * U).submatrix e.symm e.symm

theorem normalizedMatrix_add {ℓ c : ℕ} (V U : Matrix (Fin n) (Fin n) K)
    (e : Fin n ≃ Fin ℓ ⊕ Fin c) (M N : Matrix (Fin n) (Fin n) K) :
    normalizedMatrix V U e (M + N) = normalizedMatrix V U e M + normalizedMatrix V U e N := by
  ext i j
  simp only [normalizedMatrix, submatrix_apply, Matrix.mul_add, Matrix.add_mul]
  rfl

theorem normalizedMatrix_smul {ℓ c : ℕ} (V U : Matrix (Fin n) (Fin n) K)
    (e : Fin n ≃ Fin ℓ ⊕ Fin c) (r : K) (M : Matrix (Fin n) (Fin n) K) :
    normalizedMatrix V U e (r • M) = r • normalizedMatrix V U e M := by
  ext i j
  simp only [normalizedMatrix, submatrix_apply, Matrix.mul_smul, Matrix.smul_mul]
  rfl

theorem rank_normalizedMatrix_le {ℓ c : ℕ} (V U : Matrix (Fin n) (Fin n) K)
    (e : Fin n ≃ Fin ℓ ⊕ Fin c) (M : Matrix (Fin n) (Fin n) K) :
    (normalizedMatrix V U e M).rank ≤ M.rank := by
  rw [normalizedMatrix, rank_submatrix]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem mulVec_eq_zero_of_normalizedMatrix {ℓ c : ℕ} {V : Matrix (Fin n) (Fin n) K}
    (U : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin ℓ ⊕ Fin c) {M : Matrix (Fin n) (Fin n) K}
    (hV : IsUnit V.det) {v : Fin ℓ ⊕ Fin c → K} (h : normalizedMatrix V U e M *ᵥ v = 0) :
    M *ᵥ (U *ᵥ (v ∘ e)) = 0 := by
  rw [normalizedMatrix, submatrix_mulVec_equiv, Equiv.symm_symm] at h
  have h' : (V * M * U) *ᵥ (v ∘ e) = 0 := by
    funext i
    have := congrFun h (e i)
    simpa using this
  rw [← mulVec_mulVec, ← mulVec_mulVec] at h'
  calc M *ᵥ (U *ᵥ (v ∘ e)) = (V⁻¹ * V) *ᵥ (M *ᵥ (U *ᵥ (v ∘ e))) := by
        rw [nonsing_inv_mul V hV, one_mulVec]
    _ = V⁻¹ *ᵥ (V *ᵥ (M *ᵥ (U *ᵥ (v ∘ e)))) := (mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [h', mulVec_zero]

theorem pow_le_rpow_mul_of_count {q : ℝ} (hq : 1 ≤ q) {n ℓ c g m : ℕ} {t A : ℝ}
    (hn : n = ℓ + c) (hg : g ≤ c) (hm : 2 ≤ m) (hgc : (c - g) * (m - 1) ≤ ℓ)
    (hA : q ^ ((ℓ + g : ℕ) : ℝ) * q ^ ((n : ℝ) - m * t) ≤ A) :
    (q ^ n) ^ 2 ≤ q ^ ((ℓ : ℝ) / (m - 1) + m * t) * A := by
  have hq0 : 0 < q := by linarith
  have hm1 : (0 : ℝ) < m - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hD : ((c - g : ℕ) : ℝ) ≤ ℓ / (m - 1) := by
    rw [le_div_iff₀ hm1]
    have h1 : (((c - g) * (m - 1) : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast hgc
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m)] at h1
    push_cast at h1
    exact h1
  rw [Nat.cast_sub hg] at hD
  have hexp : ((2 * n : ℕ) : ℝ) ≤ ((ℓ : ℝ) / (m - 1) + m * t) + (((ℓ + g : ℕ) : ℝ) +
      ((n : ℝ) - m * t)) := by
    rw [hn]
    push_cast
    linarith
  calc (q ^ n) ^ 2 = q ^ ((2 * n : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, ← pow_mul, mul_comm]
    _ ≤ q ^ (((ℓ : ℝ) / (m - 1) + m * t) + (((ℓ + g : ℕ) : ℝ) + ((n : ℝ) - m * t))) :=
        Real.rpow_le_rpow_of_exponent_le hq hexp
    _ = q ^ ((ℓ : ℝ) / (m - 1) + m * t) * (q ^ ((ℓ + g : ℕ) : ℝ) * q ^ ((n : ℝ) - m * t)) := by
        rw [Real.rpow_add hq0]
        congr 1
        exact Real.rpow_add hq0 _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hA (Real.rpow_nonneg hq0.le _)

end Bilinear

section Coordinates

variable {K : Type} [Field K] {n ℓ c : ℕ}

noncomputable def coordinateVector (P : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin ℓ ⊕ Fin c) :
    (Fin ℓ ⊕ Fin c → K) →ₗ[K] Fin n → K :=
  P.mulVecLin ∘ₗ LinearMap.funLeft K K e

noncomputable def coordinates (P : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin ℓ ⊕ Fin c) :
    (Fin n → K) →ₗ[K] Fin ℓ ⊕ Fin c → K :=
  LinearMap.funLeft K K e.symm ∘ₗ P⁻¹.mulVecLin

theorem coordinateVector_apply (P : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin ℓ ⊕ Fin c)
    (v : Fin ℓ ⊕ Fin c → K) : coordinateVector P e v = P *ᵥ (v ∘ e) :=
  rfl

theorem coordinates_apply (P : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin ℓ ⊕ Fin c)
    (y : Fin n → K) : coordinates P e y = (P⁻¹ *ᵥ y) ∘ e.symm :=
  rfl

theorem coordinateVector_coordinates {P : Matrix (Fin n) (Fin n) K} (e : Fin n ≃ Fin ℓ ⊕ Fin c)
    (hP : IsUnit P.det) (y : Fin n → K) : coordinateVector P e (coordinates P e y) = y := by
  rw [coordinateVector_apply, coordinates_apply]
  have h : ((P⁻¹ *ᵥ y) ∘ e.symm) ∘ e = P⁻¹ *ᵥ y := by
    funext i
    simp
  rw [h, mulVec_mulVec, mul_nonsing_inv P hP, one_mulVec]

theorem coordinates_coordinateVector {P : Matrix (Fin n) (Fin n) K}
    (e : Fin n ≃ Fin ℓ ⊕ Fin c) (hP : IsUnit P.det) (v : Fin ℓ ⊕ Fin c → K) :
    coordinates P e (coordinateVector P e v) = v := by
  rw [coordinateVector_apply, coordinates_apply, mulVec_mulVec, nonsing_inv_mul P hP, one_mulVec]
  funext α
  simp

theorem coordinateVector_eq_add (P : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin ℓ ⊕ Fin c)
    (Y : Fin ℓ ⊕ Fin c → K) :
    coordinateVector P e Y =
      ∑ k, Y (Sum.inl k) • coordinateVector P e (Pi.single (Sum.inl k) 1) +
        coordinateVector P e (Sum.elim 0 (Y ∘ Sum.inr)) := by
  have hY : Y = ∑ k, Y (Sum.inl k) • Pi.single (Sum.inl k) 1 +
      Sum.elim (0 : Fin ℓ → K) (Y ∘ Sum.inr) := by
    funext α
    rcases α with k | k <;> simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hY]
  rw [map_add, map_sum]
  simp only [map_smul]

theorem coordinateVector_elim_zero (P : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin ℓ ⊕ Fin c)
    (u : Fin ℓ → K) :
    coordinateVector P e (Sum.elim u 0) =
      ∑ k, u k • coordinateVector P e (Pi.single (Sum.inl k) 1) := by
  have hu : (Sum.elim u 0 : Fin ℓ ⊕ Fin c → K) = ∑ k, u k • Pi.single (Sum.inl k) 1 := by
    funext α
    rcases α with k | k <;> simp [Finset.sum_apply, Pi.single_apply]
  rw [hu, map_sum]
  simp only [map_smul]

def matrixEntry (k : Fin ℓ) (j : Fin c) : Matrix (Fin ℓ) (Fin c) K →ₗ[K] K where
  toFun M := M k j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def upperRightBlock (V P : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin ℓ ⊕ Fin c)
    (L : (Fin n → K) →ₗ[K] Matrix (Fin n) (Fin n) K) :
    (Fin n → K) →ₗ[K] Matrix (Fin ℓ) (Fin c) K where
  toFun x := (normalizedMatrix V P e (L x)).toBlocks₁₂
  map_add' x y := by
    ext i j
    simp only [map_add, normalizedMatrix_add]
    rfl
  map_smul' r x := by
    ext i j
    simp only [map_smul, normalizedMatrix_smul, RingHom.id_apply]
    rfl

noncomputable def eliminationForm (S : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    (P : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin ℓ ⊕ Fin c) (a : Fin n → K)
    (π : (Fin n → K) →ₗ[K] Fin n → K) (B : (Fin n → K) →ₗ[K] Matrix (Fin ℓ) (Fin c) K)
    (h : Fin 4 → Fin n → K) : K :=
  S ![π (h 0), coordinateVector P e (Sum.elim 0 (coordinates P e (h 1) ∘ Sum.inr)), h 2, h 3] -
    S ![a, coordinateVector P e (Sum.elim (B (π (h 0)) *ᵥ (coordinates P e (h 1) ∘ Sum.inr)) 0),
      h 2, h 3]

theorem eliminationForm_apply (S : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    (P : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin ℓ ⊕ Fin c) (a : Fin n → K)
    (π : (Fin n → K) →ₗ[K] Fin n → K) (B : (Fin n → K) →ₗ[K] Matrix (Fin ℓ) (Fin c) K)
    (x y z w : Fin n → K) :
    eliminationForm S P e a π B ![x, y, z, w] =
      S ![π x, coordinateVector P e (Sum.elim 0 (coordinates P e y ∘ Sum.inr)), z, w] -
        S ![a, coordinateVector P e (Sum.elim (B (π x) *ᵥ (coordinates P e y ∘ Sum.inr)) 0),
          z, w] :=
  rfl

theorem sub_eliminationForm_eq_sum (S : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    {P : Matrix (Fin n) (Fin n) K} (e : Fin n ≃ Fin ℓ ⊕ Fin c) (hP : IsUnit P.det)
    (a : Fin n → K) (π : (Fin n → K) →ₗ[K] Fin n → K)
    (B : (Fin n → K) →ₗ[K] Matrix (Fin ℓ) (Fin c) K) {c' : ℕ}
    (μ : Fin c' → (Fin n → K) →ₗ[K] K) (v : Fin c' → Fin n → K)
    (hπ : ∀ x, x = π x + ∑ i, μ i x • v i) (h : Fin 4 → Fin n → K) :
    S h - eliminationForm S P e a π B h =
      ∑ i, μ i (h 0) * S ![v i, h 1, h 2, h 3] +
      ∑ k, coordinates P e (h 1) (Sum.inl k) *
        S ![π (h 0), coordinateVector P e (Pi.single (Sum.inl k) 1), h 2, h 3] +
      ∑ k, (B (π (h 0)) *ᵥ (coordinates P e (h 1) ∘ Sum.inr)) k *
        S ![a, coordinateVector P e (Pi.single (Sum.inl k) 1), h 2, h 3] := by
  have hS : S h = S ![h 0, h 1, h 2, h 3] := by
    congr 1
    funext l
    fin_cases l <;> rfl
  have h₀ : S ![h 0, h 1, h 2, h 3] = S ![π (h 0), h 1, h 2, h 3] +
      ∑ i, μ i (h 0) * S ![v i, h 1, h 2, h 3] := by
    conv_lhs => rw [hπ (h 0)]
    rw [apply_add_left, apply_sum_smul_left]
  have h₁ : S ![π (h 0), h 1, h 2, h 3] = ∑ k, coordinates P e (h 1) (Sum.inl k) *
        S ![π (h 0), coordinateVector P e (Pi.single (Sum.inl k) 1), h 2, h 3] +
      S ![π (h 0), coordinateVector P e (Sum.elim 0 (coordinates P e (h 1) ∘ Sum.inr)), h 2,
        h 3] := by
    conv_lhs => rw [← coordinateVector_coordinates e hP (h 1), coordinateVector_eq_add]
    rw [apply_add_right, apply_sum_smul_right]
  have h₂ : S ![a, coordinateVector P e (Sum.elim (B (π (h 0)) *ᵥ
      (coordinates P e (h 1) ∘ Sum.inr)) 0), h 2, h 3] =
      ∑ k, (B (π (h 0)) *ᵥ (coordinates P e (h 1) ∘ Sum.inr)) k *
        S ![a, coordinateVector P e (Pi.single (Sum.inl k) 1), h 2, h 3] := by
    rw [coordinateVector_elim_zero, apply_sum_smul_right]
  rw [eliminationForm, h₂, hS, h₀, h₁]
  ring

theorem isMultilinearOn_eliminationForm (S : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    {P : Matrix (Fin n) (Fin n) K} (e : Fin n ≃ Fin ℓ ⊕ Fin c) (hP : IsUnit P.det)
    (a : Fin n → K) (π : (Fin n → K) →ₗ[K] Fin n → K)
    (B : (Fin n → K) →ₗ[K] Matrix (Fin ℓ) (Fin c) K) {c' : ℕ}
    (μ : Fin c' → (Fin n → K) →ₗ[K] K) (v : Fin c' → Fin n → K)
    (hπ : ∀ x, x = π x + ∑ i, μ i x • v i) :
    IsMultilinearOn univ (eliminationForm S P e a π B) ∧
      Statements.PartitionRankLE (fun h => S h - eliminationForm S P e a π B h)
        (c' + ℓ + ℓ) := by
  have hS := isMultilinearOn_of_multilinearMap S
  have hA₁ : ∀ _ : Fin c', ({0} : Finset (Fin 4)).Nonempty ∧ ({0} : Finset (Fin 4))ᶜ.Nonempty :=
    fun _ => ⟨by decide, by decide⟩
  have hA₂ : ∀ _ : Fin ℓ, ({1} : Finset (Fin 4)).Nonempty ∧ ({1} : Finset (Fin 4))ᶜ.Nonempty :=
    fun _ => ⟨by decide, by decide⟩
  have hA₃ : ∀ _ : Fin ℓ, ({0} ∪ {1} : Finset (Fin 4)).Nonempty ∧
      ({0} ∪ {1} : Finset (Fin 4))ᶜ.Nonempty := fun _ => ⟨by decide, by decide⟩
  have ha₁ : ∀ i, IsMultilinearOn ({0} : Finset (Fin 4)) fun h : Fin 4 → Fin n → K =>
      μ i (h 0) := fun i => isMultilinearOn_linearMap_apply (μ i) 0
  have hb₁ : ∀ i, IsMultilinearOn ({0} : Finset (Fin 4))ᶜ fun h : Fin 4 → Fin n → K =>
      S ![v i, h 1, h 2, h 3] := fun i =>
    (isMultilinearOn_piecewise S {0}ᶜ ![v i, 0, 0, 0]).congr fun h => by
      congr 1
      funext l
      fin_cases l <;> simp [Finset.piecewise]
  have ha₂ : ∀ k : Fin ℓ, IsMultilinearOn ({1} : Finset (Fin 4)) fun h : Fin 4 → Fin n → K =>
      coordinates P e (h 1) (Sum.inl k) := fun k =>
    (isMultilinearOn_linearMap_apply (LinearMap.proj (Sum.inl k) ∘ₗ coordinates P e) 1).congr
      fun _ => rfl
  have hb₂ : ∀ k : Fin ℓ, IsMultilinearOn ({1} : Finset (Fin 4))ᶜ fun h : Fin 4 → Fin n → K =>
      S ![π (h 0), coordinateVector P e (Pi.single (Sum.inl k) 1), h 2, h 3] := fun k =>
    (isMultilinearOn_comp_linearMap (isMultilinearOn_piecewise S {1}ᶜ
      ![0, coordinateVector P e (Pi.single (Sum.inl k) 1), 0, 0])
      ![π, LinearMap.id, LinearMap.id, LinearMap.id]).congr fun h => by
      congr 1
      funext l
      fin_cases l <;> simp [Finset.piecewise]
  have hB : ∀ (k : Fin ℓ) (j : Fin c), IsMultilinearOn ({0} : Finset (Fin 4))
      fun h : Fin 4 → Fin n → K => B (π (h 0)) k j := fun k j =>
    (isMultilinearOn_linearMap_apply (matrixEntry k j ∘ₗ B ∘ₗ π) 0).congr fun _ => rfl
  have hY : ∀ j : Fin c, IsMultilinearOn ({1} : Finset (Fin 4)) fun h : Fin 4 → Fin n → K =>
      coordinates P e (h 1) (Sum.inr j) := fun j =>
    (isMultilinearOn_linearMap_apply (LinearMap.proj (Sum.inr j) ∘ₗ coordinates P e) 1).congr
      fun _ => rfl
  have ha₃ : ∀ k : Fin ℓ, IsMultilinearOn ({0} ∪ {1} : Finset (Fin 4))
      fun h : Fin 4 → Fin n → K => (B (π (h 0)) *ᵥ (coordinates P e (h 1) ∘ Sum.inr)) k :=
    fun k => (IsMultilinearOn.sum univ fun j _ =>
      isMultilinearOn_mul (hB k j) (hY j) (by decide)).congr fun _ => rfl
  have hb₃ : ∀ k : Fin ℓ, IsMultilinearOn ({0} ∪ {1} : Finset (Fin 4))ᶜ
      fun h : Fin 4 → Fin n → K =>
        S ![a, coordinateVector P e (Pi.single (Sum.inl k) 1), h 2, h 3] := fun k => by
    have hc : ({0} ∪ {1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
    rw [hc]
    exact (isMultilinearOn_piecewise S {2, 3}
      ![a, coordinateVector P e (Pi.single (Sum.inl k) 1), 0, 0]).congr fun h => by
        congr 1
        funext l
        fin_cases l <;> simp [Finset.piecewise]
  have hid := sub_eliminationForm_eq_sum S e hP a π B μ v hπ
  refine ⟨(hS.sub (((isMultilinearOn_univ_sum_mul (fun _ : Fin c' => {0}) _ _ ha₁ hb₁).add
      (isMultilinearOn_univ_sum_mul (fun _ : Fin ℓ => {1}) _ _ ha₂ hb₂)).add
      (isMultilinearOn_univ_sum_mul (fun _ : Fin ℓ => {0} ∪ {1}) _ _ ha₃ hb₃))).congr
      fun h => ?_, ?_⟩
  · linear_combination hid h
  · have h₁ := partitionRankLE_of_sum_mul (by norm_num) (fun _ : Fin c' => ({0} : Finset (Fin 4)))
      _ _ hA₁ ha₁ hb₁ fun _ => rfl
    have h₂ := partitionRankLE_of_sum_mul (by norm_num) (fun _ : Fin ℓ => ({1} : Finset (Fin 4)))
      _ _ hA₂ ha₂ hb₂ fun _ => rfl
    have h₃ := partitionRankLE_of_sum_mul (by norm_num)
      (fun _ : Fin ℓ => ({0} ∪ {1} : Finset (Fin 4))) _ _ hA₃ ha₃ hb₃ fun _ => rfl
    rw [Fintype.card_fin] at h₁ h₂ h₃
    exact partitionRankLE_congr (partitionRankLE_add (by norm_num)
      (partitionRankLE_add (by norm_num) h₁ h₂) h₃) fun h => (hid h).symm

theorem eliminationForm_eq_sum (S : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    (P : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin ℓ ⊕ Fin c) (a : Fin n → K)
    (π : (Fin n → K) →ₗ[K] Fin n → K) (B : (Fin n → K) →ₗ[K] Matrix (Fin ℓ) (Fin c) K)
    (x y z w : Fin n → K) (Δ : Finset K) (v : K → Fin ℓ ⊕ Fin c → K)
    (h₁ : ∑ ξ ∈ Δ, v ξ = Sum.elim (-(B (π x) *ᵥ (coordinates P e y ∘ Sum.inr))) 0)
    (h₂ : ∑ ξ ∈ Δ, ξ • v ξ = Sum.elim (0 : Fin ℓ → K) (coordinates P e y ∘ Sum.inr)) :
    eliminationForm S P e a π B ![x, y, z, w] =
      ∑ ξ ∈ Δ, S ![a + ξ • π x, coordinateVector P e (v ξ), z, w] := by
  have hs : ∀ ξ : K, S ![a + ξ • π x, coordinateVector P e (v ξ), z, w] =
      S ![a, coordinateVector P e (v ξ), z, w] +
        ξ * S ![π x, coordinateVector P e (v ξ), z, w] := fun ξ =>
    apply_add_smul_left S _ _ _ _ _ ξ
  have e₁ : ∑ ξ ∈ Δ, S ![a, coordinateVector P e (v ξ), z, w] =
      S ![a, coordinateVector P e (∑ ξ ∈ Δ, v ξ), z, w] := by
    rw [map_sum, apply_sum_right]
  have e₂ : ∑ ξ ∈ Δ, ξ * S ![π x, coordinateVector P e (v ξ), z, w] =
      S ![π x, coordinateVector P e (∑ ξ ∈ Δ, ξ • v ξ), z, w] := by
    rw [map_sum, apply_sum_right]
    refine sum_congr rfl fun ξ _ => ?_
    rw [map_smul, apply_smul_right]
  have hneg : (Sum.elim (-(B (π x) *ᵥ (coordinates P e y ∘ Sum.inr))) 0 :
      Fin ℓ ⊕ Fin c → K) = -Sum.elim (B (π x) *ᵥ (coordinates P e y ∘ Sum.inr)) 0 := by
    funext α
    rcases α with k | k <;> simp
  rw [eliminationForm_apply, sum_congr rfl fun ξ _ => hs ξ, sum_add_distrib, e₁, e₂, h₁, h₂,
    hneg, map_neg, apply_neg_right]
  ring

theorem fibreMatrix_eliminationForm_eq_sum (S : (Fin 4 → Fin n → K) →ₘₗ[K] K)
    (P : Matrix (Fin n) (Fin n) K) (e : Fin n ≃ Fin ℓ ⊕ Fin c) (a : Fin n → K)
    (π : (Fin n → K) →ₗ[K] Fin n → K) (B : (Fin n → K) →ₗ[K] Matrix (Fin ℓ) (Fin c) K)
    (hT : IsMultilinearOn univ (eliminationForm S P e a π B)) (x y : Fin n → K)
    (Δ : Finset K) (v : K → Fin ℓ ⊕ Fin c → K)
    (h₁ : ∑ ξ ∈ Δ, v ξ = Sum.elim (-(B (π x) *ᵥ (coordinates P e y ∘ Sum.inr))) 0)
    (h₂ : ∑ ξ ∈ Δ, ξ • v ξ = Sum.elim (0 : Fin ℓ → K) (coordinates P e y ∘ Sum.inr)) :
    fibreMatrix (B0055.toMultilinearMap _ hT) ![x, y] =
      ∑ ξ ∈ Δ, fibreMatrix S ![a + ξ • π x, coordinateVector P e (v ξ)] := by
  ext i j
  rw [Matrix.sum_apply]
  exact eliminationForm_eq_sum S P e a π B x y _ _ Δ v h₁ h₂

theorem card_filter_coordinates_mem [Fintype K] [DecidableEq K] {P : Matrix (Fin n) (Fin n) K}
    (e : Fin n ≃ Fin ℓ ⊕ Fin c) (hP : IsUnit P.det) (G : Submodule K (Fin c → K))
    [DecidablePred fun y : Fin n → K => coordinates P e y ∘ Sum.inr ∈ G] :
    #(univ.filter fun y : Fin n → K => coordinates P e y ∘ Sum.inr ∈ G) =
      Fintype.card K ^ (ℓ + Module.finrank K G) := by
  classical
  let E : (Fin n → K) ≃ (Fin ℓ ⊕ Fin c → K) :=
    ⟨coordinates P e, coordinateVector P e, coordinateVector_coordinates e hP,
      coordinates_coordinateVector e hP⟩
  calc #(univ.filter fun y : Fin n → K => coordinates P e y ∘ Sum.inr ∈ G)
      = #(univ.filter fun Y : Fin ℓ ⊕ Fin c → K => Y ∘ Sum.inr ∈ G) :=
        card_equiv E fun y => by simp [E]
    _ = #(univ.filter fun p : (Fin ℓ → K) × (Fin c → K) => p.2 ∈ G) :=
        card_equiv (Equiv.sumArrowEquivProdArrow _ _ _) fun Y => by
          simp only [mem_filter, mem_univ, true_and]
          exact Iff.rfl
    _ = #(univ : Finset (Fin ℓ → K)) * #(univ.filter fun y : Fin c → K => y ∈ G) := by
        rw [← card_product]
        congr 1
        ext p
        simp
    _ = Fintype.card K ^ (ℓ + Module.finrank K G) := by
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, pow_add, ← Fintype.card_subtype]
        simp only [Fintype.card_eq_nat_card]
        rw [Nat.card_eq_fintype_card (α := G), Module.card_eq_pow_finrank (K := K) (V := G),
          Nat.card_eq_fintype_card (α := K)]

end Coordinates

end B0138
