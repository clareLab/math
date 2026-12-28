module

public import B0176.Valuation.LexExample
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace B0176

open Finset

universe u v

section AppendRow

variable {R : Type*} {r s : ℕ}

def appendRow (B : Matrix (Fin r) (Fin s) R) (w : Fin s → R) : Matrix (Fin (r + 1)) (Fin s) R :=
  Matrix.of (Fin.lastCases w fun i => B i)

@[simp]
theorem appendRow_castSucc (B : Matrix (Fin r) (Fin s) R) (w : Fin s → R) (i : Fin r) (k : Fin s) :
    appendRow B w (Fin.castSucc i) k = B i k := by
  simp [appendRow]

@[simp]
theorem appendRow_last (B : Matrix (Fin r) (Fin s) R) (w : Fin s → R) (k : Fin s) :
    appendRow B w (Fin.last r) k = w k := by
  simp [appendRow]

theorem transpose_appendRow_one_mul [CommRing R] (B : Matrix (Fin r) (Fin s) R) :
    Matrix.transpose (appendRow (1 : Matrix (Fin r) (Fin r) R) 0) * appendRow B 0 = B := by
  ext i k
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp [Matrix.one_apply]

theorem map_appendRow [CommRing R] {S : Type*} [CommRing S] (f : R →+* S)
    (B : Matrix (Fin r) (Fin s) R)
    (w : Fin s → R) : (appendRow B w).map f = appendRow (B.map f) (f ∘ w) := by
  ext i k
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

theorem appendRow_mul [CommRing R] {t : ℕ} (B : Matrix (Fin r) (Fin s) R) (w : Fin s → R)
    (H : Matrix (Fin s) (Fin t) R) : appendRow B w * H = appendRow (B * H) (Matrix.vecMul w H) := by
  ext i k
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem map_appendRow_zero [CommRing R] {S : Type*} [CommRing S] (f : R →+* S)
    (B : Matrix (Fin r) (Fin s) R) : (appendRow B 0).map f = appendRow (B.map f) 0 := by
  ext i k
  refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

end AppendRow

section LatticeSeries

variable {K : Type u} [Field K] {Γ : Type v} [AddCommGroup Γ] [LinearOrder Γ]
  [IsOrderedAddMonoid Γ] (v : AddValuation K (WithTop Γ))

def integralSeries : Subring (PowerSeries K) := (PowerSeries.map (integer v).subtype).range

theorem mem_integralSeries {f : PowerSeries K} :
    f ∈ integralSeries v ↔ ∀ n, PowerSeries.coeff n f ∈ integer v := by
  constructor
  · rintro ⟨g, rfl⟩ n
    rw [PowerSeries.coeff_map]
    exact (PowerSeries.coeff n g).2
  · intro h
    refine ⟨PowerSeries.mk fun n => ⟨_, h n⟩, PowerSeries.ext fun n => ?_⟩
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rfl

theorem map_mem_integralSeries (g : PowerSeries (integer v)) :
    PowerSeries.map (integer v).subtype g ∈ integralSeries v :=
  RingHom.mem_range_self _ g

theorem X_pow_mul_mem_integralSeries {f : PowerSeries K} (hf : f ∈ integralSeries v) (N : ℕ) :
    PowerSeries.X ^ N * f ∈ integralSeries v :=
  Subring.mul_mem _ (Subring.pow_mem _
    (RingHom.mem_range.mpr ⟨PowerSeries.X, PowerSeries.map_X _⟩) N) hf

theorem mul_mem_integralSeries {m n p : ℕ} {P : Matrix (Fin m) (Fin n) (PowerSeries K)}
    {Q : Matrix (Fin n) (Fin p) (PowerSeries K)} (hP : ∀ i j, P i j ∈ integralSeries v)
    (hQ : ∀ i j, Q i j ∈ integralSeries v) (i : Fin m) (j : Fin p) :
    (P * Q) i j ∈ integralSeries v := by
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hP i k) (hQ k j)

theorem mul_mem_integer {m n p : ℕ} {P : Matrix (Fin m) (Fin n) K} {Q : Matrix (Fin n) (Fin p) K}
    (hP : ∀ i j, P i j ∈ integer v) (hQ : ∀ i j, Q i j ∈ integer v) (i : Fin m) (j : Fin p) :
    (P * Q) i j ∈ integer v := by
  rw [Matrix.mul_apply]
  exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hP i k) (hQ k j)

theorem coeff_map_C_mul {m n p : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (h : Matrix (Fin n) (Fin p) (PowerSeries K)) (i : Fin m) (j : Fin p) (k : ℕ) :
    PowerSeries.coeff k ((A.map PowerSeries.C * h) i j) =
      (A * h.map (PowerSeries.coeff k)) i j := by
  simp only [Matrix.mul_apply, map_sum, Matrix.map_apply, PowerSeries.coeff_C_mul]

theorem map_C_mul_mem_integralSeries {m n p : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (h : Matrix (Fin n) (Fin p) (PowerSeries K))
    (hA : ∀ k i j, (A * h.map (PowerSeries.coeff k)) i j ∈ integer v) (i : Fin m) (j : Fin p) :
    (A.map PowerSeries.C * h) i j ∈ integralSeries v :=
  (mem_integralSeries v).mpr fun k => by rw [coeff_map_C_mul]; exact hA k i j

structure LatticeChain (r : ℕ) where
  basis : ℕ → Matrix (Fin r) (Fin r) K
  row : ℕ → Fin r → K
  transition : ℕ → Matrix (Fin (r + 1)) (Fin (r + 1)) (integer v)
  inverse : ℕ → Matrix (Fin (r + 1)) (Fin (r + 1)) (integer v)
  basis_zero : basis 0 = 1
  inverse_mul : ∀ i, inverse i * transition i = 1
  transition_mul : ∀ i, (transition i).map (integer v).subtype * appendRow (basis (i + 1)) 0 =
    appendRow (basis i) (row (i + 1))

namespace LatticeChain

variable {v} {r : ℕ} (L : LatticeChain v r)

theorem isUnit_det (i : ℕ) : IsUnit (L.transition i).det :=
  Matrix.isUnit_det_of_left_inverse (L.inverse_mul i)

def weight (N : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) (PowerSeries (integer v)) :=
  Matrix.diagonal (Fin.lastCases (PowerSeries.X ^ N) fun _ => 1)

def completion : ℕ → Matrix (Fin (r + 1)) (Fin (r + 1)) (PowerSeries (integer v))
  | 0 => 1
  | i + 1 => completion i * weight (2 ^ (i + 1)) * (L.transition i).map PowerSeries.C

def partialSeries (i : ℕ) : Matrix (Fin (r + 1)) (Fin r) (PowerSeries K) :=
  (L.completion i).map (PowerSeries.map (integer v).subtype) *
    (appendRow (L.basis i) 0).map PowerSeries.C

def series : Matrix (Fin (r + 1)) (Fin r) (PowerSeries K) :=
  Matrix.of fun p k => PowerSeries.mk fun n => PowerSeries.coeff n (L.partialSeries n p k)

theorem map_weight_mul (N : ℕ) (B : Matrix (Fin r) (Fin r) K) (w : Fin r → K) :
    (weight (v := v) N).map (PowerSeries.map (integer v).subtype) *
        (appendRow B w).map PowerSeries.C =
      (appendRow B 0).map PowerSeries.C +
        (PowerSeries.X ^ N : PowerSeries K) • (appendRow 0 w).map PowerSeries.C := by
  ext p k
  rw [weight, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul]
  refine Fin.lastCases ?_ (fun i => ?_) p <;> simp

theorem partialSeries_succ (i : ℕ) : L.partialSeries (i + 1) = L.partialSeries i +
    (PowerSeries.X ^ 2 ^ (i + 1) : PowerSeries K) •
      ((L.completion i).map (PowerSeries.map (integer v).subtype) *
        (appendRow 0 (L.row (i + 1))).map PowerSeries.C) := by
  have hM : ((L.transition i).map PowerSeries.C).map (PowerSeries.map (integer v).subtype) =
      ((L.transition i).map (integer v).subtype).map PowerSeries.C := by
    ext p q
    simp [PowerSeries.map_C]
  have hT : ((L.transition i).map (integer v).subtype).map PowerSeries.C *
      (appendRow (L.basis (i + 1)) 0).map PowerSeries.C =
      (appendRow (L.basis i) (L.row (i + 1))).map PowerSeries.C := by
    rw [← Matrix.map_mul, L.transition_mul]
  simp only [partialSeries, completion, Matrix.map_mul, hM, Matrix.mul_assoc, hT, map_weight_mul,
    Matrix.mul_add, Matrix.mul_smul]

theorem partialSeries_eq_add {i j : ℕ} (h : i ≤ j) : ∃ E : Matrix (Fin (r + 1)) (Fin r)
    (PowerSeries K), L.partialSeries j =
      L.partialSeries i + (PowerSeries.X ^ 2 ^ (i + 1) : PowerSeries K) • E := by
  induction j, h using Nat.le_induction with
  | base => exact ⟨0, by rw [smul_zero, add_zero]⟩
  | succ j hij ih =>
    obtain ⟨E, hE⟩ := ih
    have hp : 2 ^ (j + 1) = 2 ^ (i + 1) + (2 ^ (j + 1) - 2 ^ (i + 1)) :=
      (Nat.add_sub_cancel' (Nat.pow_le_pow_right two_pos (by omega))).symm
    refine ⟨E + (PowerSeries.X ^ (2 ^ (j + 1) - 2 ^ (i + 1)) : PowerSeries K) •
      ((L.completion j).map (PowerSeries.map (integer v).subtype) *
        (appendRow 0 (L.row (j + 1))).map PowerSeries.C), ?_⟩
    rw [L.partialSeries_succ, hE, smul_add, smul_smul, ← pow_add, ← hp, add_assoc]

theorem coeff_X_pow_mul_of_lt {f : PowerSeries K} {N n : ℕ} (h : n < N) :
    PowerSeries.coeff n (PowerSeries.X ^ N * f) = 0 := by
  simp [PowerSeries.coeff_X_pow_mul', show ¬ N ≤ n by omega]

theorem coeff_X_pow_mul_self (f : PowerSeries K) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.X ^ m * f) = PowerSeries.coeff 0 f := by
  simp [PowerSeries.coeff_X_pow_mul']

theorem coeff_series (n : ℕ) (p : Fin (r + 1)) (k : Fin r) :
    PowerSeries.coeff n (L.series p k) = PowerSeries.coeff n (L.partialSeries n p k) :=
  PowerSeries.coeff_mk n fun n => PowerSeries.coeff n (L.partialSeries n p k)

theorem series_eq_add (i : ℕ) : ∃ E : Matrix (Fin (r + 1)) (Fin r) (PowerSeries K),
    L.series = L.partialSeries i + (PowerSeries.X ^ 2 ^ (i + 1) : PowerSeries K) • E := by
  have hdvd : ∀ p k, (PowerSeries.X ^ 2 ^ (i + 1) : PowerSeries K) ∣
      L.series p k - L.partialSeries i p k := by
    intro p k
    refine PowerSeries.X_pow_dvd_iff.mpr fun m hm => ?_
    rw [map_sub, coeff_series, sub_eq_zero]
    rcases le_total i m with him | hmi
    · obtain ⟨E, hE⟩ := L.partialSeries_eq_add him
      rw [hE, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
        coeff_X_pow_mul_of_lt hm, add_zero]
    · obtain ⟨E, hE⟩ := L.partialSeries_eq_add hmi
      have hm' : m < 2 ^ (m + 1) :=
        lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right two_pos (by omega))
      rw [hE, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
        coeff_X_pow_mul_of_lt hm', add_zero]
  refine ⟨Matrix.of fun p k => Classical.choose (hdvd p k), ?_⟩
  ext p k
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    ← Classical.choose_spec (hdvd p k), add_sub_cancel]

theorem partialSeries_mul_mem {s : ℕ} (h : Matrix (Fin r) (Fin s) (PowerSeries K))
    (hB : ∀ i n p q, (L.basis i * h.map (PowerSeries.coeff n)) p q ∈ integer v) (i : ℕ)
    (p : Fin (r + 1)) (q : Fin s) : (L.partialSeries i * h) p q ∈ integralSeries v := by
  induction i generalizing p q with
  | zero =>
    have h0 : L.partialSeries 0 = (appendRow (L.basis 0) 0).map PowerSeries.C := by
      rw [partialSeries, completion, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
    rw [h0]
    refine map_C_mul_mem_integralSeries v _ h (fun n p' q' => ?_) p q
    rw [appendRow_mul]
    refine Fin.lastCases ?_ (fun j => ?_) p'
    · simp
    · simpa using hB 0 n j q'
  | succ i ih =>
    rw [L.partialSeries_succ, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc]
    refine Subring.add_mem _ (ih p q) (X_pow_mul_mem_integralSeries v ?_ _)
    refine mul_mem_integralSeries v (fun a b => map_mem_integralSeries v _) (fun a b => ?_) p q
    refine map_C_mul_mem_integralSeries v _ h (fun n p' q' => ?_) a b
    have hrow : ∀ q', Matrix.vecMul (L.row (i + 1)) (h.map (PowerSeries.coeff n)) q' ∈
        integer v := by
      intro q'
      have e := congrArg (fun A => (A * h.map (PowerSeries.coeff n)) (Fin.last r) q')
        (L.transition_mul i)
      simp only [appendRow_mul, appendRow_last] at e
      rw [← e, Matrix.mul_assoc]
      refine mul_mem_integer v (fun a b => ?_) (fun a b => ?_) _ _
      · exact ((L.transition i) a b).2
      · rw [appendRow_mul]
        refine Fin.lastCases ?_ (fun j => ?_) a
        · simp
        · simpa using hB (i + 1) n j b
    rw [appendRow_mul]
    refine Fin.lastCases ?_ (fun j => ?_) p'
    · simpa using hrow q'
    · simp

theorem series_mul_mem {s : ℕ} (h : Matrix (Fin r) (Fin s) (PowerSeries K))
    (hB : ∀ i n p q, (L.basis i * h.map (PowerSeries.coeff n)) p q ∈ integer v)
    (p : Fin (r + 1)) (q : Fin s) : (L.series * h) p q ∈ integralSeries v := by
  refine (mem_integralSeries v).mpr fun n => ?_
  obtain ⟨E, hE⟩ := L.series_eq_add n
  have hn : n < 2 ^ (n + 1) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right two_pos (by omega))
  rw [hE, Matrix.add_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    map_add, coeff_X_pow_mul_of_lt hn, add_zero]
  exact (mem_integralSeries v).mp (L.partialSeries_mul_mem h hB n p q) n

theorem det_completion (i : ℕ) : ∃ u : integer v, IsUnit u ∧
    (L.completion i).det = PowerSeries.C u * PowerSeries.X ^ (2 ^ (i + 1) - 2) := by
  induction i with
  | zero => exact ⟨1, isUnit_one, by simp [completion]⟩
  | succ i ih =>
    obtain ⟨u, hu, hdet⟩ := ih
    refine ⟨u * (L.transition i).det, hu.mul (L.isUnit_det i), ?_⟩
    have h2 : 2 ≤ 2 ^ (i + 1) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right two_pos (by omega)
    have he : 2 ^ (i + 1 + 1) - 2 = (2 ^ (i + 1) - 2) + 2 ^ (i + 1) := by
      rw [pow_succ]
      omega
    have hdM : ((L.transition i).map PowerSeries.C).det = PowerSeries.C (L.transition i).det :=
      (RingHom.map_det _ _).symm
    rw [completion, Matrix.det_mul, Matrix.det_mul, hdet, weight, Matrix.det_diagonal,
      Fin.prod_univ_castSucc, hdM, he, pow_add]
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, prod_const_one, one_mul, map_mul]
    ring

theorem basis_mul_constantCoeff_mem {s : ℕ} (U : Matrix (Fin r) (Fin s) (PowerSeries (integer v)))
    (hU : ∀ p q, (L.series * U.map (PowerSeries.map (integer v).subtype)) p q ∈
      integralSeries v) (i : ℕ) (p : Fin r) (q : Fin s) :
    (L.basis i * (U.map PowerSeries.constantCoeff).map (integer v).subtype) p q ∈ integer v := by
  obtain ⟨u, hu, hdet⟩ := L.det_completion i
  obtain ⟨E, hE⟩ := L.series_eq_add i
  set ι := PowerSeries.map (integer v).subtype with hι
  set J := Matrix.transpose (appendRow (1 : Matrix (Fin r) (Fin r) (PowerSeries (integer v))) 0)
  set W := J * (L.completion i).adjugate
  have hWC : W * L.completion i = (L.completion i).det • J := by
    rw [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
  have hJ : J.map ι * (appendRow (L.basis i) 0).map PowerSeries.C =
      (L.basis i).map PowerSeries.C := by
    rw [map_appendRow_zero, Matrix.transpose_map, map_appendRow_zero,
      Matrix.map_one _ (map_zero _) (map_one _)]
    exact transpose_appendRow_one_mul _
  have hWF : W.map ι * L.partialSeries i =
      ι (L.completion i).det • (L.basis i).map PowerSeries.C := by
    rw [partialSeries, ← Matrix.mul_assoc, ← Matrix.map_mul, hWC,
      Matrix.map_smul' ι _ _ (map_mul ι), Matrix.smul_mul, hJ]
  have hmain : W.map ι * (L.series * U.map ι) =
      ι (L.completion i).det • ((L.basis i).map PowerSeries.C * U.map ι) +
        (PowerSeries.X ^ 2 ^ (i + 1) : PowerSeries K) • (W.map ι * E * U.map ι) := by
    rw [hE, ← Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, hWF, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.smul_mul]
  have hint : (W.map ι * (L.series * U.map ι)) p q ∈ integralSeries v :=
    mul_mem_integralSeries v (fun a b => map_mem_integralSeries v _) (fun a b => hU a b) p q
  have hc := (mem_integralSeries v).mp hint (2 ^ (i + 1) - 2)
  have hlt : 2 ^ (i + 1) - 2 < 2 ^ (i + 1) := by
    have := pow_pos (two_pos : (0 : ℕ) < 2) (i + 1)
    omega
  have hU0 : (U.map ι).map (PowerSeries.coeff 0) =
      (U.map PowerSeries.constantCoeff).map (integer v).subtype := by
    ext a b
    show PowerSeries.coeff 0 (PowerSeries.map (integer v).subtype (U a b)) =
      ((PowerSeries.constantCoeff (U a b) : integer v) : K)
    rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rfl
  have hιdet : ι (L.completion i).det =
      PowerSeries.C ((u : integer v) : K) * PowerSeries.X ^ (2 ^ (i + 1) - 2) := by
    rw [hdet, map_mul, map_pow, hι, PowerSeries.map_C, PowerSeries.map_X]
    rfl
  rw [hmain, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    map_add, coeff_X_pow_mul_of_lt hlt, add_zero, hιdet, mul_assoc, PowerSeries.coeff_C_mul,
    coeff_X_pow_mul_self, coeff_map_C_mul, hU0] at hc
  obtain ⟨w, rfl⟩ := hu
  have h1 : ((↑(w⁻¹) * ↑w : integer v) : K) = 1 := by
    rw [Units.inv_mul]
    rfl
  have h2 := Subring.mul_mem _ (↑(w⁻¹) : integer v).2 hc
  rw [← mul_assoc, show ((↑(w⁻¹) : integer v) : K) * ((w : integer v) : K) = 1 from h1,
    one_mul] at h2
  exact h2

end LatticeChain

end LatticeSeries

end B0176
