module

public import B0191.Hyperlinear.Cheeger
public import B0191.Hyperlinear.HilbertSchmidtSums

@[expose] public section

namespace B0191.Spectral

open Matrix

theorem sqrt_sum_sq_le_add {ι : Type*} [Fintype ι] {a b c : ι → ℝ} (hc : ∀ j, 0 ≤ c j)
    (h : ∀ j, c j ≤ a j + b j) :
    Real.sqrt (∑ j, c j ^ 2) ≤ Real.sqrt (∑ j, a j ^ 2) + Real.sqrt (∑ j, b j ^ 2) := by
  have hcs := sum_mul_mul_le_sqrt_mul_sqrt (fun _ => (1 : ℝ)) a b (fun _ => zero_le_one)
  simp only [one_mul] at hcs
  have hA := Real.sq_sqrt (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (a j))
  have hB := Real.sq_sqrt (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (b j))
  have e : ∀ j, (a j + b j) ^ 2 = a j ^ 2 + 2 * (a j * b j) + b j ^ 2 := fun j => by ring
  have h1 : ∑ j, c j ^ 2 ≤ (Real.sqrt (∑ j, a j ^ 2) + Real.sqrt (∑ j, b j ^ 2)) ^ 2 := by
    calc ∑ j, c j ^ 2 ≤ ∑ j, (a j + b j) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hc j) (h j) 2
      _ = ∑ j, a j ^ 2 + 2 * ∑ j, a j * b j + ∑ j, b j ^ 2 := by
          simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := by
          rw [add_sq, hA, hB]
          linarith
  calc Real.sqrt (∑ j, c j ^ 2)
      ≤ Real.sqrt ((Real.sqrt (∑ j, a j ^ 2) + Real.sqrt (∑ j, b j ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt h1
    _ = _ := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem isContraction_of_isProjection {n : Type*} [Fintype n] [DecidableEq n]
    {p : Matrix n n ℂ} (hp : pᴴ = p) (hp2 : p * p = p) : IsContraction p :=
  isContraction_of_isIdempotentElem (by rw [hp, hp2, hp]) (by rw [hp, hp2]; exact hp2)

theorem hilbertSchmidtSq_of_isProjection {n : Type*} [Fintype n] {p : Matrix n n ℂ}
    (hp : pᴴ = p) (hp2 : p * p = p) : hilbertSchmidtSq p = p.trace.re := by
  rw [hilbertSchmidtSq_eq_trace, hp, hp2]

variable {ι n : Type*} [Fintype ι] [Fintype n]

theorem commutatorEnergy_eq_sum_sq_norm (u : ι → Matrix n n ℂ) (x : Matrix n n ℂ) :
    commutatorEnergy u x = (∑ j, hilbertSchmidtNorm (u j * x - x * u j) ^ 2) /
      (4 * Fintype.card ι * Fintype.card n) := by
  simp only [hilbertSchmidtNorm_sq]
  rfl

theorem commutatorEnergy_nonneg (u : ι → Matrix n n ℂ) (x : Matrix n n ℂ) :
    0 ≤ commutatorEnergy u x :=
  div_nonneg (Finset.sum_nonneg fun _ _ => hilbertSchmidtSq_nonneg _) (by positivity)

theorem sqrt_commutatorEnergy_le_of_le {u : ι → Matrix n n ℂ} {x y z : Matrix n n ℂ}
    (h : ∀ j, hilbertSchmidtNorm (u j * z - z * u j) ≤
      hilbertSchmidtNorm (u j * x - x * u j) + hilbertSchmidtNorm (u j * y - y * u j)) :
    Real.sqrt (commutatorEnergy u z) ≤
      Real.sqrt (commutatorEnergy u x) + Real.sqrt (commutatorEnergy u y) := by
  have hN : (0 : ℝ) ≤ 4 * Fintype.card ι * Fintype.card n := by positivity
  simp only [commutatorEnergy_eq_sum_sq_norm, Real.sqrt_div' _ hN]
  rw [← add_div]
  exact div_le_div_of_nonneg_right
    (sqrt_sum_sq_le_add (fun j => hilbertSchmidtNorm_nonneg _) h) (Real.sqrt_nonneg _)

theorem sqrt_commutatorEnergy_add_le (u : ι → Matrix n n ℂ) (x y : Matrix n n ℂ) :
    Real.sqrt (commutatorEnergy u (x + y)) ≤
      Real.sqrt (commutatorEnergy u x) + Real.sqrt (commutatorEnergy u y) := by
  refine sqrt_commutatorEnergy_le_of_le fun j => ?_
  rw [show u j * (x + y) - (x + y) * u j = (u j * x - x * u j) + (u j * y - y * u j) by
    noncomm_ring]
  exact hilbertSchmidtNorm_add_le _ _

theorem commutatorEnergy_neg (u : ι → Matrix n n ℂ) (x : Matrix n n ℂ) :
    commutatorEnergy u (-x) = commutatorEnergy u x := by
  unfold commutatorEnergy
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show u j * -x - -x * u j = -(u j * x - x * u j) by noncomm_ring, ← neg_one_smul ℂ,
    hilbertSchmidtSq_smul]
  simp

theorem sqrt_commutatorEnergy_sub_le (u : ι → Matrix n n ℂ) (x y : Matrix n n ℂ) :
    Real.sqrt (commutatorEnergy u (x - y)) ≤
      Real.sqrt (commutatorEnergy u x) + Real.sqrt (commutatorEnergy u y) := by
  rw [sub_eq_add_neg, ← commutatorEnergy_neg u y]
  exact sqrt_commutatorEnergy_add_le u x (-y)

variable [DecidableEq n]

theorem hilbertSchmidtSq_commutator_le {w : Matrix n n ℂ} (hw : w ∈ unitaryGroup n ℂ)
    (x : Matrix n n ℂ) : hilbertSchmidtSq (w * x - x * w) ≤ 4 * hilbertSchmidtSq x := by
  have h := hilbertSchmidtNorm_sub_le (w * x) (x * w)
  have h1 : hilbertSchmidtNorm (w * x) = hilbertSchmidtNorm x := by
    rw [hilbertSchmidtNorm, hilbertSchmidtSq_unitary_mul hw, hilbertSchmidtNorm]
  have h2 : hilbertSchmidtNorm (x * w) = hilbertSchmidtNorm x := by
    rw [hilbertSchmidtNorm, hilbertSchmidtSq_mul_unitary hw, hilbertSchmidtNorm]
  rw [h1, h2] at h
  rw [← hilbertSchmidtNorm_sq, ← hilbertSchmidtNorm_sq]
  have h0 := hilbertSchmidtNorm_nonneg (w * x - x * w)
  nlinarith

omit [DecidableEq n] in
theorem commutatorEnergy_le_of_sum_le {u : ι → Matrix n n ℂ} {x : Matrix n n ℂ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ j, hilbertSchmidtSq (u j * x - x * u j) ≤ 4 * c) :
    commutatorEnergy u x ≤ c / Fintype.card n := by
  unfold commutatorEnergy
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_div]
    positivity
  · have hι : (0 : ℝ) < Fintype.card ι := by exact_mod_cast h0
    have hs : ∑ j, hilbertSchmidtSq (u j * x - x * u j) ≤ 4 * Fintype.card ι * c := by
      calc ∑ j, hilbertSchmidtSq (u j * x - x * u j) ≤ ∑ _j : ι, 4 * c :=
            Finset.sum_le_sum fun j _ => h j
        _ = 4 * Fintype.card ι * c := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    refine (div_le_div_of_nonneg_right hs (by positivity)).trans_eq ?_
    rw [mul_div_mul_left _ _ (by positivity : (4 * Fintype.card ι : ℝ) ≠ 0)]

theorem commutatorEnergy_le_hilbertSchmidtSq {u : ι → Matrix n n ℂ}
    (hu : ∀ j, u j ∈ unitaryGroup n ℂ) (x : Matrix n n ℂ) :
    commutatorEnergy u x ≤ hilbertSchmidtSq x / Fintype.card n :=
  commutatorEnergy_le_of_sum_le (hilbertSchmidtSq_nonneg x)
    fun j => hilbertSchmidtSq_commutator_le (hu j) x

omit [DecidableEq n] in
theorem hilbertSchmidtSq_sub_comm (x y : Matrix n n ℂ) :
    hilbertSchmidtSq (y - x) = hilbertSchmidtSq (x - y) := by
  rw [← neg_sub, ← neg_one_smul ℂ (x - y), hilbertSchmidtSq_smul]
  simp

theorem commutatorEnergy_le_two_mul_add {u : ι → Matrix n n ℂ}
    (hu : ∀ j, u j ∈ unitaryGroup n ℂ) (x y : Matrix n n ℂ) :
    commutatorEnergy u y ≤
      2 * commutatorEnergy u x + 2 * (hilbertSchmidtSq (x - y) / Fintype.card n) := by
  have h := sqrt_commutatorEnergy_add_le u x (y - x)
  rw [add_sub_cancel] at h
  have h2 := commutatorEnergy_le_hilbertSchmidtSq hu (y - x)
  rw [hilbertSchmidtSq_sub_comm] at h2
  have hx := Real.sq_sqrt (commutatorEnergy_nonneg u x)
  have hyx := Real.sq_sqrt (commutatorEnergy_nonneg u (y - x))
  have hy := Real.sq_sqrt (commutatorEnergy_nonneg u y)
  have h0 := Real.sqrt_nonneg (commutatorEnergy u y)
  have h1 : commutatorEnergy u y ≤
      (Real.sqrt (commutatorEnergy u x) + Real.sqrt (commutatorEnergy u (y - x))) ^ 2 := by
    rw [← hy]
    exact pow_le_pow_left₀ h0 h 2
  nlinarith [sq_nonneg (Real.sqrt (commutatorEnergy u x) -
    Real.sqrt (commutatorEnergy u (y - x)))]

theorem commutator_conjTranspose_eq {w : Matrix n n ℂ} (hw : w ∈ unitaryGroup n ℂ)
    (x : Matrix n n ℂ) :
    w * (w * xᴴ - xᴴ * w)ᴴ * w = w * x - x * w := by
  have h1 : w * wᴴ = 1 := mem_unitaryGroup_iff.mp hw
  have h2 : wᴴ * w = 1 := mem_unitaryGroup_iff'.mp hw
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc w x, Matrix.mul_assoc (w * x),
    h2, Matrix.mul_one, ← Matrix.mul_assoc w wᴴ, h1, Matrix.one_mul]

theorem commutatorEnergy_conjTranspose {u : ι → Matrix n n ℂ}
    (hu : ∀ j, u j ∈ unitaryGroup n ℂ) (x : Matrix n n ℂ) :
    commutatorEnergy u xᴴ = commutatorEnergy u x := by
  unfold commutatorEnergy
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← commutator_conjTranspose_eq (hu j) x, hilbertSchmidtSq_mul_unitary (hu j),
    hilbertSchmidtSq_unitary_mul (hu j), hilbertSchmidtSq_conjTranspose]

theorem sqrt_commutatorEnergy_mul_le (u : ι → Matrix n n ℂ) {x y : Matrix n n ℂ}
    (hx : IsContraction x) (hy : IsContraction yᴴ) :
    Real.sqrt (commutatorEnergy u (x * y)) ≤
      Real.sqrt (commutatorEnergy u x) + Real.sqrt (commutatorEnergy u y) := by
  refine sqrt_commutatorEnergy_le_of_le fun j => ?_
  rw [show u j * (x * y) - x * y * u j = (u j * x - x * u j) * y + x * (u j * y - y * u j) by
    noncomm_ring]
  refine (hilbertSchmidtNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact hilbertSchmidtNorm_mul_le_of_isContraction hy _
  · exact hx.hilbertSchmidtNorm_mul_le _

theorem commutatorEnergy_conjTranspose_mul_le {u : ι → Matrix n n ℂ}
    (hu : ∀ j, u j ∈ unitaryGroup n ℂ) {V : Matrix n n ℂ} (hV : IsContraction Vᴴ) :
    commutatorEnergy u (Vᴴ * V) ≤ 4 * commutatorEnergy u V := by
  have h := sqrt_commutatorEnergy_mul_le u hV hV
  rw [commutatorEnergy_conjTranspose hu] at h
  have h0 := Real.sqrt_nonneg (commutatorEnergy u (Vᴴ * V))
  have h1 := Real.sq_sqrt (commutatorEnergy_nonneg u (Vᴴ * V))
  have h2 := Real.sq_sqrt (commutatorEnergy_nonneg u V)
  nlinarith

theorem commutator_eq_off_diagonal (w p : Matrix n n ℂ) :
    w * p - p * w = (1 - p) * w * p - p * w * (1 - p) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  abel

theorem hilbertSchmidtSq_commutator_projection (w : Matrix n n ℂ) {p : Matrix n n ℂ}
    (hp : pᴴ = p) (hp2 : p * p = p) :
    hilbertSchmidtSq (w * p - p * w) =
      hilbertSchmidtSq ((1 - p) * w * p) + hilbertSchmidtSq (p * w * (1 - p)) := by
  have hq : (1 - p) * p = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hp2, sub_self]
  rw [commutator_eq_off_diagonal w p, show (1 - p) * w * p - p * w * (1 - p) =
      (1 - p) * w * p + (-1 : ℂ) • (p * w * (1 - p)) by
    rw [neg_one_smul]
    exact sub_eq_add_neg _ _, hilbertSchmidtSq_add, hilbertSchmidtSq_smul]
  have hz : ((-1 : ℂ) • (p * w * (1 - p)))ᴴ * ((1 - p) * w * p) = 0 := by
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_sub,
      conjTranspose_one, hp, Matrix.smul_mul]
    rw [show (1 - p) * (wᴴ * p) * ((1 - p) * w * p) =
      (1 - p) * wᴴ * (p * (1 - p)) * w * p by simp only [Matrix.mul_assoc]]
    rw [show p * (1 - p) = 0 by rw [Matrix.mul_sub, Matrix.mul_one, hp2, sub_self]]
    simp
  rw [hz]
  simp

theorem hilbertSchmidtSq_commutator_projection_le {w : Matrix n n ℂ}
    (hw : w ∈ unitaryGroup n ℂ) {p : Matrix n n ℂ} (hp : pᴴ = p) (hp2 : p * p = p) :
    hilbertSchmidtSq (w * p - p * w) ≤ 2 * p.trace.re := by
  have hc : IsContraction (1 - p) := isContraction_of_isProjection
    (by rw [conjTranspose_sub, conjTranspose_one, hp])
    (by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, hp2, sub_self, sub_zero])
  rw [hilbertSchmidtSq_commutator_projection w hp hp2]
  have h1 : hilbertSchmidtSq ((1 - p) * w * p) ≤ p.trace.re := by
    rw [Matrix.mul_assoc]
    refine (hc.hilbertSchmidtSq_mul_le _).trans_eq ?_
    rw [hilbertSchmidtSq_unitary_mul hw, hilbertSchmidtSq_of_isProjection hp hp2]
  have h2 : hilbertSchmidtSq (p * w * (1 - p)) ≤ p.trace.re := by
    rw [← hilbertSchmidtSq_conjTranspose, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_sub, conjTranspose_one, hp]
    refine (hc.hilbertSchmidtSq_mul_le _).trans ?_
    exact (hilbertSchmidtSq_unitary_mul (conjTranspose_mem_unitaryGroup hw) p).trans
      (hilbertSchmidtSq_of_isProjection hp hp2) |>.le
  linarith

end B0191.Spectral
