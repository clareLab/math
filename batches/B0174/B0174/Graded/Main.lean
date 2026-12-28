module

public import B0174.Linear.Perturbation
public import B0174.Graded.Bound
public import B0174.Graded.Shift

@[expose] public section

namespace B0174

open Module B0038 Polynomial

noncomputable section

variable {k : Type*} [Field k]
variable {V : Type*} [AddCommGroup V] [Module k V]

def liftTop (b : ℕ) : (Fin b → V) →ₗ[k] (Fin b → Monomial → V) :=
  LinearMap.pi fun c => topInclusion ∘ₗ LinearMap.proj c

def projBottom (b : ℕ) : (Fin b → Monomial → V) →ₗ[k] (Fin b → V) :=
  LinearMap.pi fun c => bottomProjection ∘ₗ LinearMap.proj c

theorem piMap_mul {U : Type*} [AddCommGroup U] [Module k U] (b : ℕ) (F G : Module.End k U) :
    piMap b (F * G) = piMap b F * piMap b G := by
  ext x j
  rfl

theorem piMap_pow {U : Type*} [AddCommGroup U] [Module k U] (b : ℕ) (F : Module.End k U)
    (n : ℕ) : piMap b (F ^ n) = piMap b F ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, piMap_one]
  | succ n ih => rw [pow_succ, pow_succ, piMap_mul, ih]

theorem conj_pow_succ {U E : Type*} [AddCommGroup U] [Module k U] [AddCommGroup E] [Module k E]
    (j : U →ₗ[k] E) (q : E →ₗ[k] U) (hqj : q ∘ₗ j = LinearMap.id) (F : Module.End k U)
    (n : ℕ) : (j ∘ₗ F ∘ₗ q) ^ (n + 1) = j ∘ₗ (F ^ (n + 1)) ∘ₗ q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    refine LinearMap.ext fun x => ?_
    have h := LinearMap.congr_fun hqj (F (q x))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
    simp only [mul_apply_eq_comp, LinearMap.comp_apply]
    rw [h, pow_succ F (n + 1), mul_apply_eq_comp]

theorem conj_pow_mul_pow {U E : Type*} [AddCommGroup U] [Module k U] [AddCommGroup E]
    [Module k E] (j : U →ₗ[k] E) (q : E →ₗ[k] U) (hqj : q ∘ₗ j = LinearMap.id)
    (F G : Module.End k U) (a c : ℕ) (hac : 1 ≤ a + c) :
    (j ∘ₗ F ∘ₗ q) ^ a * (j ∘ₗ G ∘ₗ q) ^ c = j ∘ₗ (F ^ a * G ^ c) ∘ₗ q := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [pow_zero, one_mul, conj_pow_succ j q hqj, pow_zero, one_mul]
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    rw [conj_pow_succ j q hqj, pow_zero, pow_zero, mul_one, mul_one]
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [conj_pow_succ j q hqj, conj_pow_succ j q hqj]
  refine LinearMap.ext fun x => ?_
  have h := LinearMap.congr_fun hqj ((G ^ (c' + 1)) (q x))
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
  simp only [mul_apply_eq_comp, LinearMap.comp_apply]
  rw [h]

theorem piMap_liftTop (b : ℕ) (A : Module.End k V) :
    piMap b (diagMap A) ∘ₗ liftTop b = liftTop b ∘ₗ piMap b A := by
  refine LinearMap.ext fun v => funext fun c => funext fun t => ?_
  cases t <;> simp [liftTop, topInclusion]

theorem piMap_top_comp_bottom (b : ℕ) (F : Module.End k V) :
    piMap b (topInclusion ∘ₗ F ∘ₗ bottomProjection) = liftTop b ∘ₗ piMap b F ∘ₗ projBottom b :=
  LinearMap.ext fun _ => funext fun _ => rfl

theorem liftTop_injective (b : ℕ) : Function.Injective (liftTop (k := k) (V := V) b) := by
  intro x y h
  funext c
  have h1 := congr_fun (congr_fun h c) Monomial.top
  simpa [liftTop, topInclusion] using h1

theorem projBottom_surjective (b : ℕ) :
    Function.Surjective (projBottom (k := k) (V := V) b) := by
  intro x
  refine ⟨fun c => Pi.single Monomial.one (x c), ?_⟩
  funext c
  simp [projBottom, bottomProjection]

theorem graded_shift_bound [IsAlgClosed k] {E : Type*} [AddCommGroup E] [Module k E]
    [FiniteDimensional k E] [FiniteDimensional k V] (b : ℕ) (hb : 1 ≤ b)
    (j : (Fin b → Monomial → V) →ₗ[k] E) (q : E →ₗ[k] (Fin b → Monomial → V))
    (hqj : q ∘ₗ j = LinearMap.id)
    (A : Module.End k V) (B : Fin 5 → Module.End k V) (hB : B 0 = 1) (γ c₁ : ℝ)
    (hγ : 0 ≤ γ)
    (hH : ∀ W : Submodule k V,
      ((min (finrank k W) (finrank k V - finrank k W) : ℕ) : ℝ) / 2 ≤
        (defect (B 4) W : ℝ) + γ * (defect (B 1) W + defect (B 2) W + defect (B 3) W) + c₁)
    (mA : ℕ) (hmA : ∀ μ : k, finrank k ↥(LinearMap.ker (A - algebraMap k _ μ)) ≤ mA)
    (T : Module.End k E) (hT : T ∘ₗ j = j ∘ₗ piMap b (diagMap A))
    (T' L' L'' : Module.End k E) (h₁ : T' * L' = L' * T') (h₂ : T' * L'' = L'' * T')
    (r : ℕ) (hrT : rk (T' - T) ≤ r)
    (hrX : rk (L' - j ∘ₗ piMap b (shiftX B) ∘ₗ q) ≤ r)
    (hrY : rk (L'' - j ∘ₗ piMap b (shiftY B) ∘ₗ q) ≤ r) :
    (finrank k V : ℝ) / 4 - b * mA / 2 - b * c₁ ≤ r * (54.5 + 144 * γ) := by
  have hjinj : Function.Injective j := fun x y h => by
    have := congrArg q h
    simpa [← LinearMap.comp_apply, hqj] using this
  have hqsurj : Function.Surjective q := fun x => ⟨j x, by
    simpa using LinearMap.congr_fun hqj x⟩
  have hinj : Function.Injective (j ∘ₗ liftTop b) :=
    hjinj.comp (liftTop_injective (k := k) (V := V) b)
  have hsurj : Function.Surjective (projBottom b ∘ₗ q) :=
    (projBottom_surjective (k := k) (V := V) b).comp hqsurj
  have hT' : T ∘ₗ (j ∘ₗ liftTop b) = (j ∘ₗ liftTop b) ∘ₗ piMap b A := by
    rw [← LinearMap.comp_assoc, hT, LinearMap.comp_assoc, piMap_liftTop, LinearMap.comp_assoc]
  set C' : Fin 5 → Module.End k E := fun i => L' ^ (i : ℕ) * L'' ^ (4 - (i : ℕ)) with hC'
  have hcomm : ∀ i, T' * C' i = C' i * T' := fun i =>
    ((Commute.pow_right h₁ _).mul_right (Commute.pow_right h₂ _)).eq
  have hrC : ∀ i, rk (C' i - (j ∘ₗ liftTop b) ∘ₗ piMap b (B i) ∘ₗ (projBottom b ∘ₗ q)) ≤
      4 * r := by
    intro i
    have hi : (i : ℕ) ≤ 4 := Nat.lt_succ_iff.mp i.2
    have e : (j ∘ₗ liftTop b) ∘ₗ piMap b (B i) ∘ₗ (projBottom b ∘ₗ q) =
        (j ∘ₗ piMap b (shiftX B) ∘ₗ q) ^ (i : ℕ) *
          (j ∘ₗ piMap b (shiftY B) ∘ₗ q) ^ (4 - (i : ℕ)) := by
      rw [conj_pow_mul_pow j q hqj _ _ _ _ (by omega), ← piMap_pow, ← piMap_pow, ← piMap_mul,
        shiftX_pow_mul_shiftY_pow B hB i, piMap_top_comp_bottom]
      rfl
    rw [e, hC']
    refine (rk_mul_sub_mul_le _ _ _ _).trans ?_
    have h1 := rk_pow_sub_pow_le L' (j ∘ₗ piMap b (shiftX B) ∘ₗ q) i
    have h2 := rk_pow_sub_pow_le L'' (j ∘ₗ piMap b (shiftY B) ∘ₗ q) (4 - i)
    have h3 := Nat.mul_le_mul_left (i : ℕ) hrX
    have h4 := Nat.mul_le_mul_left (4 - (i : ℕ)) hrY
    have h5 : (i : ℕ) * r + (4 - (i : ℕ)) * r = 4 * r := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hi]
    omega
  exact graded_bound b hb (j ∘ₗ liftTop b) (projBottom b ∘ₗ q) hinj hsurj A B hB γ c₁ hγ hH mA
    hmA T T' hT' C' hcomm r hrT hrC

theorem graded_shift_bound_aeval [IsAlgClosed k] {E : Type*} [AddCommGroup E] [Module k E]
    [FiniteDimensional k E] [FiniteDimensional k V] (b : ℕ) (hb : 1 ≤ b)
    (j : (Fin b → Monomial → V) →ₗ[k] E) (q : E →ₗ[k] (Fin b → Monomial → V))
    (hqj : q ∘ₗ j = LinearMap.id)
    (A : Module.End k V) (B : Fin 5 → Module.End k V) (hB : B 0 = 1) (γ c₁ : ℝ)
    (hγ : 0 ≤ γ)
    (hH : ∀ W : Submodule k V,
      ((min (finrank k W) (finrank k V - finrank k W) : ℕ) : ℝ) / 2 ≤
        (defect (B 4) W : ℝ) + γ * (defect (B 1) W + defect (B 2) W + defect (B 3) W) + c₁)
    (mA : ℕ) (hmA : ∀ μ : k, finrank k ↥(LinearMap.ker (A - algebraMap k _ μ)) ≤ mA)
    (T X Y : Module.End k E) (hT : T ∘ₗ j = j ∘ₗ piMap b (diagMap A)) (φ : k[X]) (e : ℕ)
    (he : 1 ≤ e) (hφ : φ.natDegree ≤ e) (hX : aeval X φ = j ∘ₗ piMap b (shiftX B) ∘ₗ q)
    (hY : aeval Y φ = j ∘ₗ piMap b (shiftY B) ∘ₗ q)
    (T' X' Y' : Module.End k E) (h₁ : T' * X' = X' * T') (h₂ : T' * Y' = Y' * T')
    (r : ℕ) (hrT : rk (T' - T) ≤ r) (hrX : rk (X' - X) ≤ r)
    (hrY : rk (Y' - Y) ≤ r) :
    (finrank k V : ℝ) / 4 - b * mA / 2 - b * c₁ ≤ (e * r : ℕ) * (54.5 + 144 * γ) := by
  refine graded_shift_bound b hb j q hqj A B hB γ c₁ hγ hH mA hmA T hT T' (aeval X' φ) (aeval Y' φ)
    (aeval_mul_comm_of_mul_comm X' T' h₁.symm φ).symm
    (aeval_mul_comm_of_mul_comm Y' T' h₂.symm φ).symm (e * r) ?_ ?_ ?_
  · exact hrT.trans (Nat.le_mul_of_pos_left r he)
  · rw [← hX]
    exact (rk_aeval_sub_aeval_le X' X φ).trans (Nat.mul_le_mul hφ hrX)
  · rw [← hY]
    exact (rk_aeval_sub_aeval_le Y' Y φ).trans (Nat.mul_le_mul hφ hrY)

end

end B0174
