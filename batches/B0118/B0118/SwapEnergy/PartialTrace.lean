module

public import B0118.SwapEnergy.TriangleInequality
public import B0118.Matrix.OperatorLipschitz

@[expose] public section

namespace B0118

open Finset Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {p : ℕ}

theorem sum_norm_sub_sq (ψ : (V → Fin p) → ℂ) (i j : V) :
    ∑ c, ‖ψ c - ψ (c ∘ Equiv.swap i j)‖ ^ 2 = 2 * swapEnergy p ψ i j := by
  rw [← norm_differenceVector_sq, differenceVector, EuclideanSpace.norm_sq_eq]

def merge (S : Finset V) (x : V) (e : (V → Fin p) × Fin p) (c : V → Fin p) : V → Fin p :=
  fun v => if v ∈ S then e.1 v else if v = x then e.2 else c v

def mergeEquiv (S : Finset V) {x : V} (hx : x ∉ S) :
    ((V → Fin p) × Fin p) × (V → Fin p) ≃ (V → Fin p) × ((V → Fin p) × Fin p) where
  toFun q := (merge S x q.1 q.2, (fun v => if v ∈ S then q.2 v else q.1.1 v, q.2 x))
  invFun r := ((fun v => if v ∈ S then r.1 v else r.2.1 v, r.1 x),
    fun v => if v ∈ S then r.2.1 v else if v = x then r.2.2 else r.1 v)
  left_inv := by
    rintro ⟨⟨s, a⟩, c⟩
    refine Prod.ext (Prod.ext (funext fun v => ?_) ?_) (funext fun v => ?_)
    · by_cases hv : v ∈ S <;> simp [merge, hv]
    · simp [merge, hx]
    · by_cases hv : v ∈ S
      · simp [hv]
      · by_cases hvx : v = x
        · simp [hvx, hx]
        · simp [merge, hv, hvx]
  right_inv := by
    rintro ⟨d, s', b⟩
    refine Prod.ext (funext fun v => ?_) (Prod.ext (funext fun v => ?_) ?_)
    · by_cases hv : v ∈ S
      · simp [merge, hv]
      · by_cases hvx : v = x
        · simp [merge, hvx, hx]
        · simp [merge, hv, hvx]
    · by_cases hv : v ∈ S <;> simp [hv]
    · simp [hx]

def mergeMultiplicity (V : Type) [Fintype V] [DecidableEq V] (p : ℕ) : ℕ :=
  Fintype.card (V → Fin p) * p

theorem sum_merge {M : Type} [AddCommMonoid M] (S : Finset V) {x : V} (hx : x ∉ S)
    (G : (V → Fin p) → M) :
    ∑ e, ∑ c, G (merge S x e c) = mergeMultiplicity V p • ∑ d, G d := by
  rw [← Fintype.sum_prod_type',
    Fintype.sum_equiv (mergeEquiv S hx) (fun q => G (merge S x q.1 q.2)) (fun r => G r.1)
      (fun q => rfl),
    Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    ← Finset.smul_sum]
  rfl

omit [Fintype V] in
theorem merge_comp_swap (S : Finset V) {x y : V} (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y)
    (e : (V → Fin p) × Fin p) (c : V → Fin p) :
    merge S x e c ∘ Equiv.swap x y = merge S y e (c ∘ Equiv.swap x y) := by
  funext v
  by_cases hvx : v = x
  · simp [merge, hvx, hx, hy, hxy, Ne.symm hxy]
  · by_cases hvy : v = y
    · simp [merge, hvy, hx, hy]
    · by_cases hv : v ∈ S
      · simp [merge, Equiv.swap_apply_def, hvx, hvy, hv]
      · simp [merge, Equiv.swap_apply_def, hvx, hvy, hv]

def swapSlot (z : V) (e : (V → Fin p) × Fin p) : (V → Fin p) × Fin p :=
  (Function.update e.1 z e.2, e.1 z)

omit [Fintype V] in
theorem swapSlot_swapSlot (z : V) (e : (V → Fin p) × Fin p) : swapSlot z (swapSlot z e) = e := by
  obtain ⟨s, a⟩ := e
  simp [swapSlot]

omit [Fintype V] in
theorem merge_swapSlot (S : Finset V) {x z : V} (hx : x ∉ S) (hz : z ∈ S)
    (e : (V → Fin p) × Fin p) (c : V → Fin p) :
    merge S x (swapSlot z e) c = merge S x e c ∘ Equiv.swap z x := by
  funext v
  by_cases hvz : v = z
  · simp [merge, swapSlot, hvz, hz, hx]
  · by_cases hvx : v = x
    · simp [merge, swapSlot, hvx, hx, hz]
    · by_cases hv : v ∈ S
      · simp [merge, swapSlot, Equiv.swap_apply_def, hvz, hvx, hv]
      · simp [merge, Equiv.swap_apply_def, hvz, hvx, hv]

def reducedMatrix (ψ : (V → Fin p) → ℂ) (S : Finset V) (x : V) :
    Matrix ((V → Fin p) × Fin p) (V → Fin p) ℂ :=
  fun e c => ψ (merge S x e c)

def sqrtReducedDensity (ψ : (V → Fin p) → ℂ) (S : Finset V) (x : V) :
    Matrix ((V → Fin p) × Fin p) ((V → Fin p) × Fin p) ℂ :=
  CFC.sqrt (reducedMatrix ψ S x * (reducedMatrix ψ S x)ᴴ)

theorem sqrtReducedDensity_mul_conjTranspose (ψ : (V → Fin p) → ℂ) (S : Finset V) (x : V) :
    sqrtReducedDensity ψ S x * (sqrtReducedDensity ψ S x)ᴴ =
      reducedMatrix ψ S x * (reducedMatrix ψ S x)ᴴ := by
  have h0 : 0 ≤ reducedMatrix ψ S x * (reducedMatrix ψ S x)ᴴ :=
    (posSemidef_self_mul_conjTranspose _).nonneg
  have hs := (CFC.sqrt_nonneg (reducedMatrix ψ S x * (reducedMatrix ψ S x)ᴴ)).posSemidef
  rw [sqrtReducedDensity, hs.1.eq, CFC.sqrt_mul_sqrt_self _ h0]

theorem sum_norm_row_sub_sq {E κ : Type} [Fintype κ] (M : Matrix E κ ℂ) (e e' : E) :
    ∑ f, ‖M e f - M e' f‖ ^ 2 =
      ((M * Mᴴ) e e - (M * Mᴴ) e e' - (M * Mᴴ) e' e + (M * Mᴴ) e' e').re := by
  simp only [Matrix.mul_apply, conjTranspose_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Complex.re_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.sub_im]
  ring

theorem sum_norm_row_sub_sq_eq {E κ κ' : Type} [Fintype κ] [Fintype κ'] (M : Matrix E κ ℂ)
    (N : Matrix E κ' ℂ) (h : M * Mᴴ = N * Nᴴ) (e e' : E) :
    ∑ f, ‖M e f - M e' f‖ ^ 2 = ∑ f, ‖N e f - N e' f‖ ^ 2 := by
  rw [sum_norm_row_sub_sq, sum_norm_row_sub_sq, h]

def columnSwap {E : Type} (M : Matrix E (V → Fin p) ℂ) (x y : V) : Matrix E (V → Fin p) ℂ :=
  fun e c => M e (c ∘ Equiv.swap x y)

theorem frobeniusSq_reducedMatrix_sub (ψ : (V → Fin p) → ℂ) (S : Finset V) {x y : V}
    (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) :
    frobeniusSq (reducedMatrix ψ S x - columnSwap (reducedMatrix ψ S y) x y) =
      2 * mergeMultiplicity V p * swapEnergy p ψ x y := by
  simp only [frobeniusSq, Matrix.sub_apply, columnSwap, reducedMatrix,
    ← merge_comp_swap S hx hy hxy]
  rw [sum_merge S hx (fun d => ‖ψ d - ψ (d ∘ Equiv.swap x y)‖ ^ 2), sum_norm_sub_sq,
    nsmul_eq_mul]
  ring

theorem frobeniusSq_sqrtReducedDensity_sub_le (ψ : (V → Fin p) → ℂ) (S : Finset V) {x y : V}
    (hx : x ∉ S) (hy : y ∉ S) (hxy : x ≠ y) :
    frobeniusSq (sqrtReducedDensity ψ S x - sqrtReducedDensity ψ S y) ≤
      4 * mergeMultiplicity V p * swapEnergy p ψ x y := by
  have hY : columnSwap (reducedMatrix ψ S y) x y * (columnSwap (reducedMatrix ψ S y) x y)ᴴ =
      reducedMatrix ψ S y * (reducedMatrix ψ S y)ᴴ := by
    ext e e'
    simp only [Matrix.mul_apply, conjTranspose_apply, columnSwap]
    exact sum_comp_perm (Equiv.swap x y)
      (fun c => reducedMatrix ψ S y e c * star (reducedMatrix ψ S y e' c))
  have h := frobeniusSq_sqrt_sub_le (reducedMatrix ψ S x) (columnSwap (reducedMatrix ψ S y) x y)
  rw [hY, frobeniusSq_reducedMatrix_sub ψ S hx hy hxy] at h
  rw [sqrtReducedDensity, sqrtReducedDensity]
  linarith

def slotDifference (z : V) (M : Matrix ((V → Fin p) × Fin p) ((V → Fin p) × Fin p) ℂ) :
    Matrix ((V → Fin p) × Fin p) ((V → Fin p) × Fin p) ℂ :=
  fun e f => (M e f - M (swapSlot z e) f) / 2

def swapSlotEquiv (z : V) : Equiv.Perm ((V → Fin p) × Fin p) :=
  Function.Involutive.toPerm (swapSlot z) (swapSlot_swapSlot z)

omit [Fintype V] in
theorem slotDifference_sub (z : V) (M N : Matrix ((V → Fin p) × Fin p) ((V → Fin p) × Fin p) ℂ) :
    slotDifference z (M - N) = slotDifference z M - slotDifference z N := by
  ext e f
  simp only [slotDifference, Matrix.sub_apply]
  ring

theorem norm_half_sub_sq_le (a b : ℂ) : ‖(a - b) / 2‖ ^ 2 ≤ (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 := by
  have h2n : ‖(2 : ℂ)‖ = 2 := by simp
  rw [norm_div, h2n, div_pow]
  have h := norm_sub_le a b
  have ha := norm_nonneg a
  have hb := norm_nonneg b
  have h2 : ‖a - b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

theorem frobeniusSq_slotDifference_le (z : V)
    (M : Matrix ((V → Fin p) × Fin p) ((V → Fin p) × Fin p) ℂ) :
    frobeniusSq (slotDifference z M) ≤ frobeniusSq M := by
  have h1 : frobeniusSq (slotDifference z M) ≤
      ∑ e, ∑ f, (‖M e f‖ ^ 2 + ‖M (swapSlot z e) f‖ ^ 2) / 2 := by
    unfold frobeniusSq slotDifference
    exact Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => norm_half_sub_sq_le _ _
  have h2 : ∑ e, ∑ f, ‖M (swapSlot z e) f‖ ^ 2 = ∑ e, ∑ f, ‖M e f‖ ^ 2 :=
    Equiv.sum_comp (swapSlotEquiv z) (fun e => ∑ f, ‖M e f‖ ^ 2)
  have h3 : ∑ e, ∑ f, (‖M e f‖ ^ 2 + ‖M (swapSlot z e) f‖ ^ 2) / 2 =
      (∑ e, ∑ f, ‖M e f‖ ^ 2 + ∑ e, ∑ f, ‖M (swapSlot z e) f‖ ^ 2) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
  rw [h3, h2] at h1
  rw [show frobeniusSq M = ∑ e, ∑ f, ‖M e f‖ ^ 2 from rfl]
  linarith

theorem frobeniusSq_slotDifference_sqrtReducedDensity (ψ : (V → Fin p) → ℂ) (S : Finset V)
    {x z : V} (hx : x ∉ S) (hz : z ∈ S) :
    frobeniusSq (slotDifference z (sqrtReducedDensity ψ S x)) =
      mergeMultiplicity V p / 2 * swapEnergy p ψ z x := by
  have hrow : ∀ e, ∑ f, ‖(sqrtReducedDensity ψ S x) e f -
      (sqrtReducedDensity ψ S x) (swapSlot z e) f‖ ^ 2 =
      ∑ c, ‖ψ (merge S x e c) - ψ (merge S x e c ∘ Equiv.swap z x)‖ ^ 2 := by
    intro e
    rw [sum_norm_row_sub_sq_eq _ _ (sqrtReducedDensity_mul_conjTranspose ψ S x)]
    simp only [reducedMatrix, merge_swapSlot S hx hz]
  have hterm : ∀ e f, ‖slotDifference z (sqrtReducedDensity ψ S x) e f‖ ^ 2 =
      ‖(sqrtReducedDensity ψ S x) e f - (sqrtReducedDensity ψ S x) (swapSlot z e) f‖ ^ 2 / 4 := by
    intro e f
    have h2n : ‖(2 : ℂ)‖ = 2 := by simp
    simp only [slotDifference]
    rw [norm_div, h2n, div_pow]
    norm_num
  simp only [frobeniusSq, hterm, ← Finset.sum_div, hrow]
  rw [sum_merge S hx (fun d => ‖ψ d - ψ (d ∘ Equiv.swap z x)‖ ^ 2), sum_norm_sub_sq,
    nsmul_eq_mul]
  ring

def flatten {E : Type} [Fintype E] (M : Matrix E E ℂ) : EuclideanSpace ℂ (E × E) :=
  WithLp.toLp 2 fun q => M q.1 q.2

theorem norm_flatten {E : Type} [Fintype E] (M : Matrix E E ℂ) :
    ‖flatten M‖ = Real.sqrt (frobeniusSq M) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, frobeniusSq,
    ← Fintype.sum_prod_type']
  rfl

theorem sqrt_frobeniusSq_sub_sq_le {E : Type} [Fintype E] (M N : Matrix E E ℂ) :
    (Real.sqrt (frobeniusSq M) - Real.sqrt (frobeniusSq N)) ^ 2 ≤ frobeniusSq (M - N) := by
  have h := abs_norm_sub_norm_le (flatten M) (flatten N)
  have e : flatten M - flatten N = flatten (M - N) := rfl
  rw [e, norm_flatten, norm_flatten, norm_flatten] at h
  rw [← sq_abs, ← Real.sq_sqrt (frobeniusSq_nonneg (M - N))]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem sq_sqrt_swapEnergy_sub_le (ψ : (V → Fin p) → ℂ) (S : Finset V) {x y z : V}
    (hx : x ∉ S) (hy : y ∉ S) (hz : z ∈ S) :
    mergeMultiplicity V p / 2 *
        (Real.sqrt (swapEnergy p ψ x z) - Real.sqrt (swapEnergy p ψ y z)) ^ 2 ≤
      frobeniusSq (sqrtReducedDensity ψ S x - sqrtReducedDensity ψ S y) := by
  have hK0 : (0 : ℝ) ≤ (mergeMultiplicity V p : ℝ) / 2 := by positivity
  have h := sqrt_frobeniusSq_sub_sq_le (slotDifference z (sqrtReducedDensity ψ S x))
    (slotDifference z (sqrtReducedDensity ψ S y))
  rw [← slotDifference_sub, frobeniusSq_slotDifference_sqrtReducedDensity ψ S hx hz,
    frobeniusSq_slotDifference_sqrtReducedDensity ψ S hy hz, swapEnergy_comm ψ z x,
    swapEnergy_comm ψ z y, Real.sqrt_mul hK0, Real.sqrt_mul hK0] at h
  have hK := Real.sq_sqrt hK0
  have h2 := frobeniusSq_slotDifference_le z
    (sqrtReducedDensity ψ S x - sqrtReducedDensity ψ S y)
  calc (mergeMultiplicity V p : ℝ) / 2 *
        (Real.sqrt (swapEnergy p ψ x z) - Real.sqrt (swapEnergy p ψ y z)) ^ 2 =
      (Real.sqrt (mergeMultiplicity V p / 2) * Real.sqrt (swapEnergy p ψ x z) -
        Real.sqrt (mergeMultiplicity V p / 2) * Real.sqrt (swapEnergy p ψ y z)) ^ 2 := by
        rw [← mul_sub, mul_pow, hK]
    _ ≤ _ := h.trans h2

end

end B0118
