module

public import B0202.SingleTuple
public import B0202.GapPairs

@[expose] public section

namespace B0202

noncomputable section

open B0191 Statements Filter Topology SoficGroups
open scoped InnerProductSpace

section Families

variable {d : ℕ} {ι : Type} [Fintype ι]

def familyEquiv (U : UnitaryMatrix d) : MatrixFamilySpace ι d ≃ₗᵢ[ℂ] MatrixFamilySpace ι d :=
  { familyConjugation U with
    invFun := familyConjugation U⁻¹
    left_inv := fun x => by
      ext i : 1
      exact (conjugationEquiv U).symm_apply_apply (x i)
    right_inv := fun x => by
      ext i : 1
      exact (conjugationEquiv U).apply_symm_apply (x i)
    norm_map' := fun x => by
      have h := familyConjugation_inner U x x
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
      have h2 : ‖familyConjugation U x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2 }

theorem familyEquiv_apply (U : UnitaryMatrix d) (x : MatrixFamilySpace ι d) :
    familyEquiv U x = familyConjugation U x := rfl

theorem familyEquiv_symm_apply (U : UnitaryMatrix d) (x : MatrixFamilySpace ι d) :
    (familyEquiv U).symm x = familyConjugation U⁻¹ x := rfl

variable {σ : Type*} [Fintype σ] (u : σ → UnitaryMatrix d)

theorem lazyAverage_familyVector (P : ι → ComplexMatrix d) :
    lazyAverage (fun s => familyEquiv (u s)) (familyVector P) =
      familyVector (fun i => matrixLazyAverage u (P i)) := by
  have e : (fun i => matrixLazyAverage u (P i)) = ((2⁻¹ : ℝ) : ℂ) • P +
      (((4 * Fintype.card σ : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ s, (conjugateFamily (u s) P + conjugateFamily (u s)⁻¹ P) := by
    funext i
    simp only [matrixLazyAverage_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      conjugateFamily, conjugationMap_apply]
  rw [e, lazyAverage_apply, map_add, map_smul, map_smul, map_sum]
  simp only [map_add, familyEquiv_apply, familyEquiv_symm_apply, familyConjugation_apply]

theorem lazyAverage_pow_familyVector (k : ℕ) (P : ι → ComplexMatrix d) :
    (lazyAverage (fun s => familyEquiv (u s)) ^ k) (familyVector P) =
      familyVector (fun i => (matrixLazyAverage u ^ k) (P i)) := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_apply_eq_comp, lazyAverage_familyVector, ih]
    simp only [pow_succ, mul_apply_eq_comp]

theorem sum_re_inner_familyVector (P Q : ι → ComplexMatrix d) :
    ∑ i, (⟪matrixVector (P i), matrixVector (Q i)⟫_ℂ).re =
      (⟪familyVector P, familyVector Q⟫_ℂ).re := by
  rw [PiLp.inner_apply, Complex.re_sum]
  rfl

theorem sum_commutatorEnergy_familyVector {G : Type} (S : Finset G) (U : G → UnitaryMatrix d)
    (p : ι → ComplexMatrix d) :
    ∑ i, Spectral.commutatorEnergy (fun s : S => (U s).val) (p i) =
      (∑ s ∈ S, ‖familyVector (conjugateFamily (U s) p) - familyVector p‖ ^ 2) /
        (4 * S.card) := by
  simp only [← commutatorEnergy_eq]
  rw [sum_commutatorEnergy]
  simp only [familyConjugation_apply]

end Families

section Shifts

variable {G : Type} [Group G] (S : Finset G)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def lazyShift (w : G → F) (g : G) : F :=
  ((2⁻¹ : ℝ) : ℂ) • w g + (((4 * Fintype.card S : ℝ)⁻¹ : ℝ) : ℂ) •
    ∑ s : S, (w (s * g) + w ((s : G)⁻¹ * g))

theorem lazyShift_sub (w w' : G → F) (g : G) :
    lazyShift S w g - lazyShift S w' g = lazyShift S (fun h => w h - w' h) g := by
  unfold lazyShift
  rw [add_sub_add_comm, ← smul_sub, ← smul_sub, ← Finset.sum_sub_distrib]
  congr 2
  refine Fintype.sum_congr _ _ fun s => ?_
  exact add_sub_add_comm _ _ _ _

theorem map_lazyShift {F' : Type*} [NormedAddCommGroup F'] [InnerProductSpace ℂ F']
    (A : F →ₗ[ℂ] F') (w : G → F) (g : G) :
    A (lazyShift S w g) = lazyShift S (fun h => A (w h)) g := by
  simp only [lazyShift, map_add, map_smul, map_sum]

theorem lazyShift_representation (π : UnitaryRepresentation G F) (x : F) (j : ℕ) (g : G) :
    (lazyShift S)^[j] (fun a => π a x) g = (lazyAverage (fun s : S => π s) ^ j) (π g x) := by
  induction j generalizing g with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', lazyShift]
    simp only [ih]
    rw [pow_succ, mul_apply_eq_comp, lazyAverage_apply, map_add, map_smul, map_smul, map_sum]
    simp only [map_add, map_mul, map_inv, LinearIsometryEquiv.coe_mul, LinearIsometryEquiv.coe_inv,
      Function.comp_apply]

theorem norm_lazyShift_le (w : G → F) (g : G) :
    ‖lazyShift S w g‖ ≤ 2⁻¹ * ‖w g‖ + (4 * Fintype.card S : ℝ)⁻¹ *
      ∑ s : S, (‖w (s * g)‖ + ‖w ((s : G)⁻¹ * g)‖) := by
  unfold lazyShift
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum fun s _ => norm_add_le _ _)) (by positivity)

theorem tendsto_norm_lazyShift {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℂ (H n)] {l : Filter ℕ} (D : ∀ n, G → H n)
    (hD : ∀ h, Tendsto (fun n => ‖D n h‖) l (𝓝 0)) (g : G) :
    Tendsto (fun n => ‖lazyShift S (D n) g‖) l (𝓝 0) := by
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => norm_lazyShift_le S (D n) g) ?_
  have h := ((hD g).const_mul 2⁻¹).add ((tendsto_finsetSum Finset.univ
    fun (s : S) _ => (hD (s * g)).add (hD ((s : G)⁻¹ * g))).const_mul
      (4 * Fintype.card S : ℝ)⁻¹)
  simpa using h

theorem tendsto_inner_lazyShift {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℂ (H n)] {l : Filter ℕ} {v : ∀ n, G → H n} {w : G → F}
    (ht : ∀ g h : G, Tendsto (fun n => ⟪v n g, v n h⟫_ℂ) l (𝓝 ⟪w g, w h⟫_ℂ))
    (i j : ℕ) (g h : G) :
    Tendsto (fun n => ⟪(lazyShift S)^[i] (v n) g, (lazyShift S)^[j] (v n) h⟫_ℂ) l
      (𝓝 ⟪(lazyShift S)^[i] w g, (lazyShift S)^[j] w h⟫_ℂ) := by
  induction i generalizing g with
  | zero =>
    induction j generalizing h with
    | zero => simpa using ht g h
    | succ j ih =>
      simp only [Function.iterate_succ_apply']
      simp only [lazyShift, inner_add_right, inner_smul_right, inner_sum]
      exact ((ih h).const_mul _).add ((tendsto_finsetSum _ fun s _ =>
        (ih _).add (ih _)).const_mul _)
  | succ i ih =>
    simp only [Function.iterate_succ_apply']
    simp only [lazyShift, inner_add_left, inner_smul_left, sum_inner]
    exact ((ih g).const_mul _).add ((tendsto_finsetSum _ fun s _ =>
      (ih _).add (ih _)).const_mul _)

theorem limit_inequality {κ : ℝ} (hgap : IsGapPair S κ) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (π : UnitaryRepresentation G E) (x : E) (m : ℕ) :
    κ * (‖x‖ ^ 2 - (⟪x, (lazyAverage (fun s : S => π s) ^ m) x⟫_ℂ).re) ≤
      (∑ s ∈ S, ‖π s x - x‖ ^ 2) / (4 * S.card) := by
  have : Nonempty S := hgap.1.to_subtype
  have hc : 0 < (S.card : ℝ) := by exact_mod_cast hgap.1.card_pos
  obtain ⟨y, hy, hz⟩ := fixed_orthogonal π x
  have hT : lazyAverage (fun s : S => π s) y = y := lazyAverage_fixed _ fun s => hy s
  have h1 := re_inner_sub_pow_le_of_fixed _ (inner_lazyAverage _)
    (re_inner_lazyAverage_nonneg _) hT x m
  rw [inner_sub_right, Complex.sub_re, re_inner_self] at h1
  have h2 := hgap.2.2 E π (x - y) fun z hz' => hz z hz'
  have he (s : G) : π s (x - y) - (x - y) = π s x - x := by
    rw [map_sub, hy s, sub_sub_sub_cancel_right]
  simp only [he] at h2
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by have := hgap.2.1; positivity :
    (0 : ℝ) ≤ κ * (4 * S.card))]

end Shifts

section ModelEstimates

variable {G : Type} [Group G] (M : UnitaryModel G) (S : Finset G)

theorem lazyAverage_orbit_sub_le [Nonempty S] (n : ℕ) {ι : Type} [Fintype ι]
    {p : ι → ComplexMatrix (M.size n)} (hp : IsOrthogonalFamily p) (g : G) :
    ‖lazyAverage (fun s : S => familyEquiv (ι := ι) (M.unitary n s)) (M.familyOrbit n p g) -
        lazyShift S (M.familyOrbit n p) g‖ ≤
      (4 * Fintype.card S : ℝ)⁻¹ * ∑ s : S,
        (2 * ‖matrixVector ((M.unitary n (s * g)).val -
          (M.unitary n s).val * (M.unitary n g).val)‖ +
        2 * ‖matrixVector ((M.unitary n (s * ((s : G)⁻¹ * g))).val -
          (M.unitary n s).val * (M.unitary n ((s : G)⁻¹ * g)).val)‖) := by
  set v := M.familyOrbit n p
  have he : lazyAverage (fun s : S => familyEquiv (ι := ι) (M.unitary n s)) (v g) -
      lazyShift S v g = (((4 * Fintype.card S : ℝ)⁻¹ : ℝ) : ℂ) • ∑ s : S,
        ((familyEquiv (ι := ι) (M.unitary n s) (v g) - v (s * g)) +
          ((familyEquiv (ι := ι) (M.unitary n s)).symm (v g) - v ((s : G)⁻¹ * g))) := by
    rw [lazyAverage_apply, lazyShift, add_sub_add_left_eq_sub, ← smul_sub,
      ← Finset.sum_sub_distrib]
    simp only [add_sub_add_comm]
  rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun s _ => (norm_add_le _ _).trans (add_le_add ?_ ?_))) (by positivity)
  · rw [norm_sub_rev]
    exact M.family_action_error s g n hp
  · have h := M.family_action_error s ((s : G)⁻¹ * g) n hp
    rw [mul_inv_cancel_left] at h
    rw [← LinearIsometryEquiv.norm_map (familyEquiv (ι := ι) (M.unitary n s)), map_sub,
      LinearIsometryEquiv.apply_symm_apply, familyEquiv_apply]
    rw [mul_inv_cancel_left]
    exact h

theorem tendsto_lazyAverage_orbit [Nonempty S] (P : ∀ n, ProjectionFamily (M.size n))
    (j : ℕ) (g : G) :
    Tendsto (fun n => ‖(lazyAverage (fun s : S =>
        familyEquiv (ι := (P n).index) (M.unitary n s)) ^ j)
          (M.familyOrbit n (P n).projections g) -
        (lazyShift S)^[j] (M.familyOrbit n (P n).projections) g‖) (hyperfilter ℕ) (𝓝 0) := by
  have hbase (g : G) : Tendsto (fun n => ‖lazyAverage (fun s : S =>
      familyEquiv (ι := (P n).index) (M.unitary n s)) (M.familyOrbit n (P n).projections g) -
        lazyShift S (M.familyOrbit n (P n).projections) g‖) (hyperfilter ℕ) (𝓝 0) := by
    refine squeeze_zero (fun n => norm_nonneg _)
      (fun n => lazyAverage_orbit_sub_le M S n (P n).orthogonal g) ?_
    have h := (tendsto_finsetSum Finset.univ fun (s : S) _ =>
      ((M.multiplicative s g).const_mul 2).add
        ((M.multiplicative s ((s : G)⁻¹ * g)).const_mul 2)).const_mul (4 * Fintype.card S : ℝ)⁻¹
    simpa using h
  induction j generalizing g with
  | zero => simp
  | succ j ih =>
    set T := fun n => lazyAverage (fun s : S =>
      familyEquiv (ι := (P n).index) (M.unitary n s))
    set v := fun n => M.familyOrbit n (P n).projections
    show Tendsto (fun n => ‖(T n ^ (j + 1)) (v n g) - (lazyShift S)^[j + 1] (v n) g‖)
      (hyperfilter ℕ) (𝓝 0)
    have he (n : ℕ) : (T n ^ (j + 1)) (v n g) - (lazyShift S)^[j + 1] (v n) g =
        (T n ^ j) (T n (v n g) - lazyShift S (v n) g) +
          lazyShift S (fun h => (T n ^ j) (v n h) - (lazyShift S)^[j] (v n) h) g := by
      rw [pow_succ, mul_apply_eq_comp, Function.iterate_succ_apply', map_sub, map_lazyShift,
        ← lazyShift_sub]
      exact (sub_add_sub_cancel _ _ _).symm
    simp only [he]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => (norm_add_le _ _).trans
      (add_le_add (norm_pow_apply_le _ (norm_lazyAverage_le _) j _) le_rfl)) ?_
    simpa using (hbase g).add (tendsto_norm_lazyShift S _ ih g)

theorem eventually_family_bound {κ : ℝ} (hgap : IsGapPair S κ) (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι]
      (p : ι → ComplexMatrix (M.size n)), IsOrthogonalFamily p →
      ∑ i, (κ * (⟪matrixVector (p i), matrixVector (p i) -
        matrixVector ((matrixLazyAverage (fun s : S => M.unitary n s) ^ m) (p i))⟫_ℂ).re -
          Spectral.commutatorEnergy (fun s : S => (M.unitary n s).val) (p i)) ≤ c := by
  classical
  have : Nonempty S := hgap.1.to_subtype
  let R (n : ℕ) (P : ProjectionFamily (M.size n)) :=
    ∑ i, (κ * (⟪matrixVector (P.projections i), matrixVector (P.projections i) -
        matrixVector ((matrixLazyAverage (fun s : S => M.unitary n s) ^ m)
          (P.projections i))⟫_ℂ).re -
      Spectral.commutatorEnergy (fun s : S => (M.unitary n s).val) (P.projections i)) ≤ c
  have aux (n) : ∃ P : ProjectionFamily (M.size n), R n P → ∀ T, R n T := by
    by_cases h : ∀ T, R n T
    · exact ⟨⟨Empty, inferInstance, Empty.elim, fun i => i.elim, fun i => i.elim,
        fun i => i.elim⟩, fun _ => h⟩
    push Not at h
    obtain ⟨P, hp⟩ := h
    exact ⟨P, fun h => (hp h).elim⟩
  choose P hP using aux
  suffices key : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), R n (P n) by
    filter_upwards [key] with n hn
    intro ι _ p hp
    exact hP n hn ⟨ι, inferInstance, p, hp⟩
  set v := fun n => M.familyOrbit n (P n).projections
  set T := fun n => lazyAverage (fun s : S => familyEquiv (ι := (P n).index) (M.unitary n s))
  obtain ⟨E, _, _, _, π, x, hx⟩ := exists_orbit_limit v (fun _ => 1)
    (fun n g => M.familyOrbit_norm n (P n).orthogonal g)
    (M.family_gram fun n => (P n).orthogonal)
  have hv1 (n : ℕ) : v n 1 = familyVector (P n).projections := by
    simp only [v, UnitaryModel.familyOrbit, M.identity, conjugateFamily_one]
  have hA (n : ℕ) : ∑ i, (⟪matrixVector ((P n).projections i),
      matrixVector ((P n).projections i) - matrixVector ((matrixLazyAverage
        (fun s : S => M.unitary n s) ^ m) ((P n).projections i))⟫_ℂ).re =
      ‖familyVector (P n).projections‖ ^ 2 -
        (⟪familyVector (P n).projections, (T n ^ m) (familyVector (P n).projections)⟫_ℂ).re := by
    rw [lazyAverage_pow_familyVector, ← re_inner_self, ← Complex.sub_re, ← inner_sub_right,
      ← map_sub, ← sum_re_inner_familyVector]
    simp only [Pi.sub_apply, matrixVector_sub]
  have hQ (n : ℕ) : ∑ i, (κ * (⟪matrixVector ((P n).projections i),
      matrixVector ((P n).projections i) - matrixVector ((matrixLazyAverage
        (fun s : S => M.unitary n s) ^ m) ((P n).projections i))⟫_ℂ).re -
      Spectral.commutatorEnergy (fun s : S => (M.unitary n s).val) ((P n).projections i)) =
      κ * (‖v n 1‖ ^ 2 - (⟪v n 1, (T n ^ m) (v n 1)⟫_ℂ).re) -
        (∑ s ∈ S, ‖v n s - v n 1‖ ^ 2) / (4 * S.card) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_commutatorEnergy_familyVector, hv1, hA]
    rfl
  have h1 : Tendsto (fun n => ‖v n 1‖ ^ 2) (hyperfilter ℕ) (𝓝 (‖x‖ ^ 2)) := by
    have h := (Complex.continuous_re.tendsto _).comp (hx 1 1)
    simp only [map_one, LinearIsometryEquiv.coe_one, id, Function.comp_def, re_inner_self] at h
    exact h
  have h2 : Tendsto (fun n => (⟪v n 1, (T n ^ m) (v n 1)⟫_ℂ).re) (hyperfilter ℕ)
      (𝓝 (⟪x, (lazyAverage (fun s : S => π s) ^ m) x⟫_ℂ).re) := by
    have hlimA := (Complex.continuous_re.tendsto _).comp
      (tendsto_inner_lazyShift S (v := v) (w := fun a => π a x) hx 0 m 1 1)
    rw [lazyShift_representation S π x m] at hlimA
    simp only [Function.iterate_zero, id, map_one, LinearIsometryEquiv.coe_one,
      Function.comp_def] at hlimA
    have hlimB : Tendsto (fun n =>
        (⟪v n 1, (T n ^ m) (v n 1) - (lazyShift S)^[m] (v n) 1⟫_ℂ).re) (hyperfilter ℕ) (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (tendsto_lazyAverage_orbit M S P m 1)
      refine (Real.norm_eq_abs _).trans_le ((Complex.abs_re_le_norm _).trans
        ((norm_inner_le_norm _ _).trans ?_))
      exact mul_le_of_le_one_left (norm_nonneg _) (M.familyOrbit_norm n (P n).orthogonal 1)
    have h := hlimA.add hlimB
    simp only [add_zero, ← Complex.add_re, ← inner_add_right, add_sub_cancel] at h
    exact h
  have h3 : Tendsto (fun n => ∑ s ∈ S, ‖v n s - v n 1‖ ^ 2) (hyperfilter ℕ)
      (𝓝 (∑ s ∈ S, ‖π s x - x‖ ^ 2)) := by
    refine tendsto_finsetSum _ fun s _ => ?_
    have h := (tendsto_norm_orbitAverage_sub S hx 0 0 s 1).pow 2
    simpa [orbitAverage] using h
  have hlim := ((h1.sub h2).const_mul κ).sub (h3.div_const (4 * S.card))
  have hL := limit_inequality S hgap π x m
  filter_upwards [hlim.eventually_lt_const (by linarith : κ * (‖x‖ ^ 2 -
    (⟪x, (lazyAverage (fun s : S => π s) ^ m) x⟫_ℂ).re) -
      (∑ s ∈ S, ‖π s x - x‖ ^ 2) / (4 * S.card) < c)] with n hn
  change _ ≤ c
  rw [hQ n]
  exact hn.le

end ModelEstimates

end

end B0202
